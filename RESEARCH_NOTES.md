# Research Notes: Erdős Problem #789 ($h(n) = \Theta(\sqrt{n})$)

最後更新：2026-12-06  
工作目錄：`/Users/justin/Desktop/gemini-math/erdos789`

---

## 1. 問題定義與截至2026年12月公開基準

- **目標題目**：[Erdős Problem #789](https://www.erdosproblems.com/789)，Lean 4規格檔為`google-deepmind/formal-conjectures`的`FormalConjectures/ErdosProblems/789.lean`（`namespace Erdos789`）。
- **核心定義**：`IsSubsetSumSeparatingCard n m`要求對任意大小為$n$的有限整數集$A\subseteq\mathbb{Z}$（允許含$0$），存在子集$B\subseteq A$滿足$|B|\ge m$，使得任意非空$S,T\subseteq B$若$\sum_{a\in T}a=\sum_{b\in S}b$必有$|T|=|S|$；$h(n)=\sup\{m\in\mathbb{N}\mid\text{IsSubsetSumSeparatingCard }n\ m\}$。
- **公開基準核對（截至2026年12月6日）**：
  - 上界：$h(n)=O(\sqrt{n})$（Straus 1966）；區間緊緻界$|B|\le 2\sqrt{N+\tfrac{1}{4}}-1$（Deshouillers與Freiman 1999）。在官方`789.lean`中，`erdos_789.variants.isBigO_sq`標為`research solved`，但尚無`formal_proof`連結。
  - 下界：$h(n)\gg(n\log n)^{1/3}$（Erdős 1962、Choi 1974）；最新突破為$h(n)\gg\sqrt{n\log\log n/\log n}$（Korsky 2026，官方`789.lean`已掛`mo271/formal-conjectures@57a0dc60`的`formal_proof`）。
  - 主猜想：$h(n)=\Theta(\sqrt{n})$（`erdos_789.variants.sq`與`sq_isBigO`）至今完全開放，無人超越Korsky 2026。
  - 小$n$紀錄：Erdős Problem a Day（2026年10月13日）已以純SAT證實$h(28)=h(29)=5$並推翻正實數引理，故不再重複投入小$n$ SAT打表。

---

## 2. 已驗證Lean 4形式化成果（0 `sorry`、0 `admit`、0 `native_decide`）

工具鏈：`leanprover/lean4:v4.37.0-rc1`，公理稽核嚴格限於`[propext, Classical.choice, Quot.sound]`。

1. **`Erdos789/UpperBound.lean`（原創形式化，0錯誤、0警告，980ms單模組編譯）**：
   - `card_layerSums_ge`：顯式嚴格遞增鏈`chainPos`，證得$|S_r|\ge r(|B|-r)+1$。
   - `pairwiseDisjoint_layerSums`、`layerSums_subset_Icc`、`six_mul_sum_layer_bound`：各層互斥且落入$[1,|B|\cdot n]$，求和閉式$6\sum_{r=1}^k(r(k-r)+1)=k^3+5k$。
   - `card_sq_le_six_mul_of_subset_Icc`、`subsetSumThreshold_sq_le`：對所有$n\in\mathbb{N}$成立$h(n)^2\le 6n$。
   - `subsetSumThreshold_le_sqrt_six_mul`：$h(n)\le\sqrt{6}\sqrt{n}$。
   - `erdos_789.variants.isBigO_sq`：完全對齊DeepMind規格的`IsBigO`定理；同步打包於`pr_isBigO_sq/789_isBigO_sq_patch.lean`。
2. **`Erdos789/KorskyLowerBound.lean`（移植自`mo271@57a0dc60`共用定義整合基準）**：
   - 單模組編譯`4.3s`通過，整合`sqrt_loglog_div_log_isBigO`、`cube_root_linearithmic_isBigO`、`isBigO_cube_root_linearithmic`、`cube_root_linearithmic`。
3. **`Erdos789/Audit.lean`**：對上下界共8個主定理獨立執行`#print axioms`，全數僅依賴`[propext, Classical.choice, Quot.sound]`。

---

## 3. Korsky 2026證明解剖與對數損失唯一源頭

透過完整閱讀`mo271_789.lean`，Korsky 2026的主不等式為：
$$\frac{m}{4k}\sum_{k<p\le X}\frac{\log p}{p}\le \underbrace{\frac{1}{m}\sum_{a\in A_0}\log|b_a|}_{H\le(2k+2)\log k}+\underbrace{\frac{1}{2}\sum_{k<p\le X}\log p}_{\le X\log 2},$$
對$X\asymp H$最佳化得$k\gg\sqrt{n\cdot\log(H/k)/(H/k)}$。

- **唯一瓶頸**：Cramer法則壓縮高度僅保證$H\le(2k+2)\log k$（即$H/k\asymp\log k$），故得$\sqrt{n\log\log n/\log n}$。若能把$H$壓成$O(k)$，不需$J\to\infty$，直接取$J=1$（$X=16k$）即可得$k\gg\sqrt{n}$。
- **X光鬆弛度稽核**（`scripts/audit_korsky_inequalities.py`）：`card_level_le`的每層上界$kp$已極緊（`max_level/(kp) = 0.822`），真正鬆弛處在Cramer高度界（實測比真實$\log|a|$鬆38.7倍以上）。

---

## 4. 六輪紅隊已嚴格排除的死路（避免重複踩坑）

| 編號 | 候選路線 | 紅隊驗證腳本 | 排除原因（數學與數值證據） |
| :---: | :--- | :--- | :--- |
| 1 | 硬壓Cramer常數或改Hadamard界 | `test_rank_height_dichotomy.py` | 剛性$r=d-1$幾何遞推令唯一本原核向量達$\log(\max D)/(d\log d)\to 1$（$d=20$達0.672），無法破$O(k\log k)$。 |
| 2 | 樸素Siegel短核覆蓋（$\dim W^\perp\ge\lceil\log k\rceil$） | `test_siegel_coverage_redteam.py` | 誘餌座標反例$D=D_{\text{rigid}}\sqcup D_{\text{free}}$令高度$1$短核向量在$P_{\text{rigid}}$上恆為$0$，覆蓋率在$d=200$跌至`0.015%`。 |
| 3 | 多維映射$B:P\to\mathbb{Z}^t$分攤高度 | `audit_korsky_inequalities.py` | 由Cauchy與Schwarz不等式$\sum|A_j|^2\ge m^2/t$，高度項的$t$完全抵消，雜訊項$X$反被放大$t$倍（實測惡化`1.5x`至`5.5x`）。 |
| 4 | 短關係截斷（只保長度$\le k'<k$關係） | `audit_korsky_inequalities.py` | 直接破壞`card_class_le`（必須保持長度$k=|D|+1$關係才能造出比$D$更大的容許集）。 |
| 5 | 低能量集均勻隨機抽樣＋機率刪除 | `test_low_energy_and_gap_threshold.py` | 在能量最低的Erdős與Turán稠密Sidon集（$A\subseteq[1,2n^2]$）上，$n=151,k=12$容許存活率跌至`47%`，$(4,3)$與$(5,4)$高階碰撞爆炸。 |
| 6 | 小質數窗提升引理全域化 | `test_small_prime_window_global.py` | 單層高跳躍團簇$P_i$確實可將質數門檻降至$p>k/M$並消掉$\log k$，但均勻跨層敵手在最高$d-O(\log k)$層撒點可撐出$B_{\text{eff}}=\Theta(k)$，使全域界退化至Korsky的`0.00002x`。 |

---

## 5. 存活資產與方向2（無高度$\mathbb{F}_p$反集中／Smith標準形）啟動藍圖

### 兩條已證明的初等局部引理
1. **緊緻窗極大性界**：若$D$為$P$的最大帶號容許集，任何$d_i>2k\sum_{j<i}d_j$的大跳躍層至多容納$2(k-1)$個$P$的元素（實測`M=2k`時$|P|/k^2$塌縮至`0.49`至`0.55`）。
2. **小質數窗提升引理**：若$P_i\subseteq[L,R]$滿足$(R-L)/L\le 1/M$，則$P_i$上任意$k$元帶號零關係必滿足$|\sum\varepsilon_a|\le k/M$，`card_class_le`門檻降至$p>k/M$。

### 方向2核心出發點（無高度$\mathbb{F}_p$行空間障礙定理，初等已證）
對任意單一質數$p\in(k,2k]$，令$K_p=W^\perp_{\mathbb{F}_p}$、壞集$B_p=\{a\in P\mid\eta_a\in\operatorname{rowspan}_{\mathbb{F}_p}(W)\}$。在$K_p$上均勻隨機取$\bar{z}$：
- 對每個$a\in P\setminus B_p$，$\Pr[\eta_a\cdot\bar{z}\not\equiv 0\pmod p]=1-1/p$；
- 結合`card_class_le`（模$p$版本完全不需整數高度！）立刻得**$|P\setminus B_p|\le p(k-1)<2k^2$**。
- 因此，欲打破Korsky的$O(k\log k)$高度壁壘，等價於研究：**為何不能讓同一個$P$對幾乎所有質數$p\in(k,2k]$同時有$|B_p|>n-2k^2$**（亦即$W$與$\eta_a$在Smith標準形下的初等因子／格點指標結構）。
