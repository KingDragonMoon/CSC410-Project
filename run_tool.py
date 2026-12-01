from c1_checker.checker import check_proof
from ltl.formula import Always, And, Atom, Eventually, Iff, Implies, Next, Not, Or, WeakUntil
from c3_search import SearchLimits, match_axiom_conclusion, prove
from examples.benchmarks import assert_verified, to_infix, parse

import re

UNARY  = {"!": Not, "G": Always, "F": Eventually, "X": Next}
BINARY = {"W": WeakUntil}
RESERVED = set(UNARY) | set(BINARY)

class Parser:
    def __init__(self, s):
        self.toks, self.i = [], 0
        for t in re.findall(r"<->|->|[()!&|]|\w+", s):
            # allow "GF p" or "FGp"-style stacked unary operators
            if re.fullmatch(r"[GFX]{2,}", t):
                self.toks += list(t)
            else:
                self.toks.append(t)

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def eat(self, expected=None):
        tok = self.peek()
        if tok is None or (expected and tok != expected):
            raise SyntaxError(f"Expected {expected!r}, got {tok!r}")
        self.i += 1
        return tok

    def parse(self):
        f = self.iff()
        if self.peek() is not None:
            raise SyntaxError(f"Unexpected token {self.peek()!r}")
        return f

    def iff(self):
        left = self.implies()
        while self.peek() == "<->":
            self.eat()
            left = Iff(left, self.implies())
        return left

    def implies(self):
        left = self.or_()
        if self.peek() == "->":
            self.eat()
            return Implies(left, self.implies())   # right-associative
        return left

    def or_(self):
        left = self.and_()
        while self.peek() == "|":
            self.eat()
            left = Or(left, self.and_())
        return left

    def and_(self):
        left = self.binary()
        while self.peek() == "&":
            self.eat()
            left = And(left, self.binary())
        return left

    def binary(self):
        left = self.unary()
        if self.peek() in BINARY:
            cls = BINARY[self.eat()]
            return cls(left, self.binary())        # right-associative
        return left

    def unary(self):
        tok = self.peek()
        if tok in UNARY:
            self.eat()
            return UNARY[tok](self.unary())
        if tok == "(":
            self.eat()
            f = self.iff()
            self.eat(")")
            return f
        if tok and tok not in RESERVED and re.fullmatch(r"\w+", tok):
            self.eat()
            return Atom(tok)
        raise SyntaxError(f"Unexpected token {tok!r}")

def from_infix(s):
    return Parser(s).parse()


def main():
    run = True
    while run:
        formula = input("Please enter an LTL formula: ")
        if formula == "stop":
            run = False
            return
        goal = from_infix(formula)
        result = prove(goal)
        if result.proof:
            assert_verified(goal, result)
            print(f"Derivation of {formula}:")
            for line in result.proof:
                readable_formula = to_infix(parse(str(line.formula)))
                print(f"{readable_formula:<70} {str(line.refs):<12} {line.rule:<12}")
        else:
            print(result.reason)

if __name__ == "__main__":
    main()