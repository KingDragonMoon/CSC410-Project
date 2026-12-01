import ast

from c1_checker.axioms import instantiate_axiom
from c1_checker.checker import check_proof
from c3_search import SearchLimits, match_axiom_conclusion, prove
from c3_search.initialization import _Placeholder, _iter_subformulas
from c3_search.targets import Strategy, target_strategies
from ltl.formula import Always, And, Atom, Eventually, Iff, Implies, Next, Not, Or, WeakUntil

UNARY = {"Always": "G", "Eventually": "F", "Next": "X", "Not": "¬"}
BINARY = {"Implies": "->", "And": "&", "Or": "v", "Until": "U",
          "Iff": "<->", "WeakUntil": "W"}

def parse(s: str):
    return to_tree(ast.parse(s.strip(), mode="eval").body)

def to_tree(node):
    if isinstance(node, ast.Call):
        return {
            "op": node.func.id,
            "args": {kw.arg: to_tree(kw.value) for kw in node.keywords},
        }
    if isinstance(node, ast.Constant):
        return node.value
    if isinstance(node, (ast.List, ast.Tuple)):
        return [to_tree(e) for e in node.elts]
    raise ValueError(f"Unexpected node: {ast.dump(node)}")

def to_infix(t):
    op, args = t["op"], t["args"]
    vals = [to_infix(v) if isinstance(v, dict) else v for v in args.values()]
    if op == "Atom":
        return vals[0]
    if op in UNARY:
        return f"{UNARY[op]}({vals[0]})"
    if op in BINARY:
        return f"({vals[0]} {BINARY[op]} {vals[1]})"
    if op in ("True_", "Top"):
        return "true"
    raise ValueError(f"Unknown operator: {op}")

def assert_verified(goal, result, limits=SearchLimits()):
    assert result.proved, result
    assert result.reason == "proved"
    assert check_proof(goal, result.proof)
    assert result.proof[-1].formula == goal
    assert len(result.proof) <= limits.max_proof_lines
    assert result.steps <= limits.max_steps
    assert len({line.formula for line in result.proof}) == len(result.proof)
    assert all(
        sum(1 for _ in _iter_subformulas(line.formula)) <= limits.max_formula_size
        for line in result.proof
    )


def test_axiom_leaves_are_closed_without_a_propositional_check():
    # goal = instantiate_axiom("A1", And(Atom("a"), Atom("b")))
    goal = Implies(Atom("p"), Eventually(Atom("p")))
    limits = SearchLimits()
    result = prove(goal, limits=limits)

    assert_verified(goal, result, limits)
    results = []
    for line in result.proof:
        readable_formula = to_infix(parse(str(line.formula)))
        results.append([readable_formula, str(line.refs), line.rule])


def main():
    # test_axiom_leaves_are_closed_without_a_propositional_check()
    first_atom, second_atom, third_atom = Atom("p"), Atom("q"), Atom("r")
    benchmarks = [
        Implies(first_atom, first_atom),    #
        Implies(Always(first_atom), first_atom),
        Implies(first_atom, Eventually(first_atom)),
        Implies(Next(first_atom), Eventually(first_atom)),
        Implies(Always(first_atom), Eventually(first_atom)),
        Implies(Always(first_atom), Next(first_atom)),
        Iff(Always(first_atom), Always(Always(first_atom))),
        Iff(Eventually(first_atom), Eventually(Eventually(first_atom))),
        Iff(Eventually(And(first_atom, second_atom)), Not(Always(Not(And(first_atom, second_atom))))),  #
        Or(first_atom, Implies(Always(second_atom), second_atom)),  #
        Implies(first_atom, Implies(Always(second_atom), second_atom)), #
        Implies(And(Always(first_atom), Not(first_atom)), second_atom), #
        Iff(Always(first_atom), And(Always(first_atom), first_atom)),   #
        Implies(Next(And(first_atom, second_atom)), Next(first_atom)),  #
        Implies(Always(Implies(first_atom, second_atom)), Implies(Eventually(first_atom), Eventually(second_atom))), #
        Always(Always(And(Implies(Always(And(first_atom, And(second_atom, third_atom))), And(Always(first_atom), Always(second_atom))), Implies(Next(And(first_atom, And(second_atom, third_atom))), Next(first_atom))))),  #
        Iff(Not(Always(first_atom)), Eventually(Not(first_atom))),
        Iff(Next(Not(first_atom)), Not(Next(first_atom))),  #
        Iff(Not(Next(first_atom)), Next(Not(first_atom))),
        #
        Implies(Always(Eventually(first_atom)), Eventually(first_atom)),
        Implies(Always(Eventually(first_atom)), Always(Eventually(Or(first_atom, second_atom)))),
        Implies(Eventually(Always(first_atom)), Always(Eventually(first_atom))),
        Implies(Always(And(first_atom, second_atom)), And(Always(first_atom), Always(second_atom))),
        Implies(And(Always(first_atom), Always(second_atom)), Always(And(first_atom, second_atom))),
        Implies(Eventually(And(first_atom, second_atom)), And(Eventually(first_atom), Eventually(second_atom))),
        # Invalids
        Implies(And(Eventually(first_atom), Eventually(second_atom)), Eventually(And(first_atom, second_atom))),
        Implies(Next(first_atom), first_atom),
        Implies(first_atom, Next(first_atom)),
        Implies(Eventually(first_atom), Always(second_atom)),
        Or(Always(first_atom), Always(Not(second_atom)))
    ]
    results = []
    derivations = []
    for goal in benchmarks:
        result = prove(goal)
        if result.proof:
            assert_verified(goal, result)
            results.append([to_infix(parse(str(goal))), "Succeeded", result.reason])
            derivations.append([result.proof, goal])
        else:
            results.append([to_infix(parse(str(goal))), "Failed", result.reason])
    with open("examples/results/results.txt", "w") as f:
        print(f"{"Input":<35} {"Result":<12} {"Reason":<12}", file=f)
        print("-" * 80, file=f)
        for result in results:
            print(f"{result[0]:<35} {result[1]:<12} {result[2]:<12}", file=f)
    
    with open("examples/results/derivations.txt", "w") as f:
        print("Derivations:\n", file=f)
        for success in derivations:
            print(f"{"Derivation of " + to_infix(parse(str(success[1]))):<70} {"References":<12} {"Rule":<12}", file=f)
            print("-" * 90, file=f)
            for line in success[0]:
                readable_formula = to_infix(parse(str(line.formula)))
                print(f"{readable_formula:<70} {str(line.refs):<12} {line.rule:<12}", file=f)
            print("\n", file=f)
    

if __name__ == "__main__":
    main()

# G p → p
# Implies(Always(Atom("p")), Atom("p"))
# p → F p
# Implies(Atom("p"), Eventually(Atom("p")))
# G p → F p
# Implies(Always(Atom("p")), Eventually(Atom("p")))
# G p → X p
# Implies(Always(Atom("p")), Next(Atom("p")))
# G p → G G p (and the converse, GG p ↔ G p)
# Iff(Always(Atom("p")), Always(Always(Atom("p"))))
# FF p ↔ F p
# Iff(Eventually(Atom("p")), Eventually(Eventually(Atom("p"))))
# ¬G p ↔ F ¬p
# Iff(Not(Always(Atom('p'))), Eventually(Not(Atom('p'))))
# ¬F p ↔ G ¬p
# Iff(Not(Eventually(Atom('p'))), Always(Not(Atom('p'))))
# ¬X p ↔ X ¬p
# Iff(Not(Next(Atom('p'))), Next(Not(Atom('p'))))
# F(p ∧ q) → (F p ∧ F q) <--should be valid
# Implies(Eventually(And(Atom('p'), Atom('q'))), And(Eventually(Atom('p')), Eventually(Atom('q'))))
# GF p → F p
# Implies(Always(Eventually(Atom('p'))), Eventually(Atom('p')))
# G F p → G F (p ∨ q)
# Implies(Always(Eventually(Atom('p'))), Always(Eventually(Or(Atom('p'), Atom('q')))))
# FG p → GF p
# Implies(Eventually(Always(Atom('p'))), Always(Eventually(Atom('p'))))

# Invalids
# (F p ∧ F q) → F(p ∧ q) is not valid
# Implies(And(Eventually(Atom('p')), Eventually(Atom('q'))), Eventually(And(Atom('p'), Atom('q'))))
# F p → G p
# Implies(Eventually(Atom('p')), Always(Atom('p')))
# G(p ∨ q) → (G p ∨ G q)
# Implies(Always(And(Atom('p'), Atom('q'))), And(Always(Atom('p')), Always(Atom('q'))))
# X p → p
# Implies(Next(Atom('p')), Atom('p'))
# p → X p
# Implies(Atom('p'), Next(Atom('p')))