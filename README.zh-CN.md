# 两台机器分轮排程的强 NP 完全性

[English](README.md) · [MathOverflow 原题](https://mathoverflow.net/questions/124631) · [Left to Solve 答案](https://github.com/lefttosolve2/open-math-agents/issues/190902)

每个不可拆分的任务分配给某一轮中的一台机器。每台机器每轮有统一负载上限，轮次耗时取两台机器的最大负载。判断各轮耗时之和能否达到总工时的一半，即使固定两台机器，也是强 NP 完全的。

归约从[三划分](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=55)出发，在等比例放大的原任务之外增加短任务和工时互不相同的长任务。达到工作量下界时，每轮两台机器的负载必然相等。每个长任务必须独占队列，并且各自占据不同轮次。把对侧负载对放大倍数取模，可恢复一个短任务和原任务中的一个三元组。反方向由三划分直接构造排程。

## Lean 验证

- `MO124631.three_partition_reduction` 验证正反两个方向，允许任意有限轮数，并证明恢复出的每组恰有三个任务。
- `MO124631.size_bounds` 验证归约恰好产生 $5q$ 个任务，以及容量和总耗时阈值的多项式上界。
- `MO124631Tests.lean` 检查一组可行实例和一组不可行实例。两条定理的公理审计只有 `propext`、`Classical.choice` 和 `Quot.sound`。

形式化范围覆盖归约与规模界。强 NP 完全性的结论还使用三划分的文献定理和 GitHub 答案中说明的多项式时间证书核验。

```sh
lake exe cache get
lake --wfail build
lake env lean MO124631Tests.lean
lake env leanchecker -v MO124631 MO124631Tests
```
