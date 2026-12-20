# 复制、取反与平方后的正规性 · Lean 复核指南 v4

**本版已完成定理一。** 想核查博客开头，请先看 `Acceptance.lean`，再读 `TMGenerator.lean` 和 `TMMain.lean`。想核查两个边缘，请从 `TMFull.lean` 开始。完整中文稿和可单独使用的引言都在压缩包内。

## 先核对命题

从串 `0` 出发。`TMGenerator.stage` 中 `false` 追加原串，`true` 追加逐位取反的串。`stage_prefix` 和 `at_stage` 分别证明前缀相容及其与二进制下标公式的一致性。令 $\omega_j$ 为所得第 $j$ 位，固定整数 $b\ge2$，令

$$
x=\sum_{j\ge0}\frac{\omega_j}{b^{j+1}},\qquad y=ax^2+dx+c,\qquad a,d,c\in\mathbb Q,\quad a\ne0 .
$$

`TMMain.generated` 证明下列两个条件等价。

1. 对每个 $\ell\ge1$ 和 $0\le w<b^\ell$，在 $0\le j<N$ 中，$y$ 的小数部分从下标 $j$ 开始的 $\ell$ 位等于字 $w$ 的比例趋于 $b^{-\ell}$。
2. 对每个 $n$ 都存在 $k\ge n$，使第 $k$ 层指令为 `true`。

`Acceptance.lean` 将第一个条件直接写为级数、取小数部分、取整、逐位比较和有限计数，再用 `exact TMMain.generated ...` 核对类型。这样可直接检查是否用了全部起点、是否允许重叠、是否对任意 $N\to\infty$ 成立。Lean 还包括平凡的空字。核对文件复用生成器的 `bit` 定义，属于命题核对，并非第二份数学证明。

| 入口 | 查看重点 |
|---|---|
| `TMMain.square`、`TMMain.classical_square` | 一般平方的充要条件，经典 Thue–Morse 平方 |
| `TMMain.uniform_iff`、`TMMain.count_iff` | 实数侧在规则族上一致成立，当且仅当闭包中每条规则都取反无穷多次，等价于前缀取反次数一致趋于无穷 |
| `TMFull.marginals` | 固定进制和两个二次多项式后，在紧族上对每个固定字和误差，先选统一长度门槛，再量化规则与低位侧相容解 |
| `TMFull.low_square` | 取低位前缀的平方为具体代表元，不需要额外整性假设 |
| `TMLowIntegral.criterion`、`TMLowIntegral.unique` | 任意非零分母的相容解存在判据和逐级模意义下的唯一性 |

低位侧在逆极限中表述。令 $u_n=\sum_{j<n}\omega_j b^j$，$Q(t)=(At^2+Bt+C)/D$，其中 $A,B,C,D$ 是整数，$AD\ne0$。`TMLowBase.Image` 要求整数代表元 $z_n$ 在降模时相容，且 $Dz_n\equiv Au_n^2+Bu_n+C\pmod{b^n}$。相容解存在当且仅当对每个 $n$ 都有 $\gcd(D,b^n)\mid Au_n^2+Bu_n+C$。工程不依赖把逆极限另行等同于若干 $p$ 进整数环的直积。

**注意字的方向。** 实数侧按最高位在前编码，低位侧按最低位在前编码。例如十进制字 `012` 在两侧均取 $\ell=3$，实数侧取 $w=12$，低位侧取 $w=210$。两个边缘各自对所有字成立。定理一没有断言这两个观测相互独立。

## 数学证明如何接通

| 正文 | 入口或文件 | 核查内容 |
|---|---|---|
| 第 3、5.2 节 | `TMPhysical.physical` | 从实际周期坐标导出共享路径的整数同余与碰撞界 |
| 第 4.3 节 | `TMDiffusion.joint_atom`、`TMFrequency.uniform_frequency` | 同时控制奇偶模数并投影到一条整数行 |
| 第 5.1 至 5.3 节 | `TMNoRun.sublinear`、`TMShared.average`、`TMGridMass.sparse` | 算术分离、共享路径平均及例外格点控制 |
| 第 5.4 节 | `TMHeavyGrid.heavy`、`TMVaryDecay.decay`、`TMDescent.next` | 对有限字符平均保持一阶矩并压低二阶矩 |
| 第 6 节 | `TMVaryCopies.vanish`、`TMAxes.vanish` | 任意长复制段的几何和相消，合并两类倒读极限 |
| 第 7 节开头 | `TMVaryWeyl.lean`、`TMVaryLengths.lean`、`TMVaryTransfer.lean` | 变动窗口的 Weyl 判据、长度恢复、等差数列与进位 |
| 低位侧 | `TMLowForm.lean`、`TMLowRead.lean`、`TMLowMain.lean` | 有理式清分母、倒读、后缀与边界误差 |

检查抽象引理有没有把困难藏进假设时，可直接看 `TMAxes.vanish` 内部构造 `TMFlow.System` 的位置。递推、平移、矩估计和衰减都在那里给出证明。主定理无需假设频率消失、混合性、复制长度上界或正熵。定理二的联合分布、条件熵替代证明与附录 A 的完整推广没有全部形式化。改变进制也会改变 $x$，此处没有绝对正规性结论。

## 从干净目录复跑

本次使用 Linux x86-64、Lean 4.37.1、Mathlib v4.37.1。复跑需要 Python 3.10 或更高版本、Git、可用的 Lean 工具链及对应的 Mathlib 编译依赖。压缩包只含项目源码、论文和复核材料，不含工具链、Mathlib、缓存或导出的大文件。

解压后进入 `TM-Lean` 目录。若使用 elan，可按以下命令准备环境。已有匹配版本的 Mathlib 和缓存时，直接在核验命令中指定其目录即可。

```bash
sha256sum -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.37.1
lean --version
git clone --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git ../mathlib4
(cd ../mathlib4 && lake exe cache get)
```

完整核验使用下面的命令。保留 `--external` 才会运行最后两项外部核验。内存紧张时可把 `--jobs 3` 改为 `--jobs 1`。

```bash
python3 verify.py --mathlib ../mathlib4 --jobs 3 --external
```

`lake build` 单独只构建 Std 部分。脚本随后重放 Std 声明，按依赖关系在临时目录编译 Mathlib 部分，执行公理审计及命题核对，并导出被审计定理的依赖闭包。正常结束时末行是 `All requested checks passed.`。若只核对核心 Lean 编译与公理审计，可省略 `--external`。`--extra-std` 是另外的可选检查，本次结果未计入该选项。

本次实际使用同版本源码归档和按 Mathlib 清单固定的依赖，借助 `--packages` 指向本地 Lake 路径配置。普通 Git 检出不需要该参数。日志中的本地绝对路径和随机临时目录名已做替换。可在 `TM-Lean` 中用 `(cd ../mathlib4 && sha256sum -c ../TM-Lean/mathlib-sources.sha256)` 比对 Mathlib 工具链、依赖清单及本工程直接导入的 Mathlib 源文件。

## 本次核验记录

- 在新目录构建 40 个 Std 模块和 90 个基于 Mathlib 的模块。`Audit.lean` 与 `AuditMath.lean` 分别核对 345 和 498 条公开定理，合计 843 条。日志中没有编译警告或错误。
- 主定理的 `#print axioms` 只列出 `propext`、`Classical.choice`、`Quot.sound`。脚本也对所有被审计定理执行白名单检查，未使用 `sorry`、`admit`、自设公理或 `native_decide` 填补证明。
- `leanexport` 产生 381,139,589 字节的导出。Con-Ron 和 Con-Leche 均以 `--verified` 接受同一批 54,032 条声明，含依赖。详见 `verification.log`。外部检查使用同一导出，并不等同于同行评议。
- 可选的整数复算命令如下。前两项的合并输出应与 `checks/results.txt` 一致。最后一项从 64 位输入的上下界核对引言里平方后的前 24 位。这些检查不用于替代极限证明。

```bash
python3 checks/Thue-Morse-universal-check.py
python3 checks/block_congruence.py
python3 checks/opening.py
```

---

本文文字采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。请署名[本项目贡献者](../README.md#license)。
