# CSC410 LTL prover

Python 3.10+ and [uv](https://docs.astral.sh/uv/) are required.

```sh
uv sync
```
## Manual Usage of the Tool

To manually enter LTL formulas into the tool, use the command `uv run run_tool.py` and follow the prompting.
Formulas should be entered with spaces between operators and atoms, with the exception of brackets and negations.
The tool accepts the following:
| Operator | Tool-accepted Symbol |
| --- | --- |
| And | `&` |
| Or | `\|` |
| Not | `!` |
| Always | `G`  |
| Eventually | `F` |
| Next | `X`  |
| Implies | `->` |
| Iff | `<->` |
| WeakUntil | `U` |
Atomics should be lowercase letters, as to not cause confusion with operators. To return to the terminal, enter 'stop'.

Example inputs:
```python
G p -> p
G(p -> X p) -> (p -> G p)
GF p -> F p
!(p U q) <-> (!p R !q)
```

## Benchmark Evaluations:

Simply run the provided `benchmark_script.sh`. Results will be generated in `examples/results`.