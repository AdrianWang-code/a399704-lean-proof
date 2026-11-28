# OEIS A399704：三个最小值猜想的 Lean 证明

[English](README.en.md) · [OEIS 原题](https://oeis.org/A399704)

对每个 n≥3，取最小的 k≥n，使 1,2,…,n−1,k 这组数的和整除积。证明：这组数在所有满足该条件的 n 个互异正整数中，同时使和、积、积÷和达到最小值。这里不主张唯一性或首证。

把合法元组的最小和问题归结为阶乘整除；n<80 用归约后的小范围算术证书，n≥80 用素因子分析构造不更大的标准候选。再由一般积下界推出另外两个最小值。详见 [纸笔审查笔记](PAPER-PROOF.md)。

## 复现

需要 [Lean](https://lean-lang.org/install/) 与 Internet 连接以取回被固定版本的首轮依赖。使用 Lean 4.26.0，mathlib 提交 `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`。

```sh
cd lean-proof
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean verification/OEISStatement.lean
```

`A399704.sigg_conjecture` 给出有限集合表述，`A399704.sigg_conjecture_tuple` 给出直接的元组表述。二者只依赖 Lean 的标准公理，没有 `sorryAx`，有限证书用普通 `decide`，不依赖额外的原生求值信任。此份工作由 ChatGPT 与 6.2 Astra 子代理协作完成，本次记录为云端验证，不表示用户已在本机复现或结果已获外部审稿。

本仓库代码和文档按 [Apache-2.0](LICENSE) 提供，限于本项目有权授权的内容。

整理这份证明是希望后来的读者能复用这条归约或由此找到更简单的论证。
