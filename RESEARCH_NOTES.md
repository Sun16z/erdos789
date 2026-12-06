# Research Notes: Erdős Problem #789 ($h(n) = \Theta(\sqrt{n})$)

最後更新：2026-12-06  
工作目錄：`/Users/justin/Desktop/gemini-math/erdos789`

---

## 1. 問題定義與截至2026年12月6日公開基準

- **目標題目**：[Erdős Problem #789](https://www.erdosproblems.com/789)，Lean 4規格檔為`google-deepmind/formal-conjectures`的`FormalConjectures/ErdosProblems/789.lean`（`namespace Erdos789`）。
- **核心定義**：`IsSubsetSumSeparatingCard n m`要求對任意大小為$n$的有限整數集$A\subseteq\mathbb{Z}$（允許含$0$），存在子集$B\subseteq A$滿足$|B|\ge m$，使得任意非空$S,T\subseteq B$若$\sum_{a\in T}a=\sum_{b\in S}b$必有$|T|=|S|$；$h(n)=\sup\{m\in\mathbb{N}\mid\text{IsSubsetSumSeparatingCard }n\ m\}$。
- **公開基準核對（截至2026年12月6日）**：
  - 上界：$h(n)=O(\sqrt{n})$（Straus 1966）；區間緊緻界$|B|\le 2\sqrt{N+\tfrac{1}{4}}-1$（Deshouillers與Freiman 1999，對充分大$N$）。在官方`789.lean`中，`erdos_789.variants.isBigO_sq`標為`research solved`，尚無`formal_proof`連結。
  - 下界：$h(n)\gg(n\log n)^{1/3}$（Erdős 1962、Choi 1974）；最新突破為$h(n)\gg\sqrt{n\log\log n/\log n}$（Korsky 2026，官方`789.lean`已掛`mo271/formal-conjectures@57a0dc60`的`formal_proof`）。
  - 主猜想：$h(n)=\Theta(\sqrt{n})$（`erdos_789.variants.sq`與`sq_isBigO`）至今完全開放，尚無人超越Korsky 2026。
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

## 3. Korsky 2026證明解剖與已排除的局部微調路線

透過完整閱讀`mo271_789.lean`，Korsky 2026主不等式為：
$$\frac{m}{4k}\sum_{k<p\le X}\frac{\log p}{p}\le \underbrace{\frac{1}{m}\sum_{a\in A_0}\log|b_a|}_{H\le(2k+2)\log k}+\underbrace{\frac{1}{2}\sum_{k<p\le X}\log p}_{\le X\log 2}.$$
最佳化$X\asymp H$得$k\gg\sqrt{n\cdot\log(H/k)/(H/k)}$；只要$H=O(k)$即可取$X=16k$直達$\sqrt{n}$。

### 已紅隊檢核並精準定界證據等級的7條舊路
1. **硬壓Cramer/Hadamard常數**：抽象高剛性矩陣確實會把唯一核向量逼到$\Omega(k\log k)$（註：`test_rank_height_dichotomy.py`初版遞推起點重複`1`，不直接當合法集合$D$）。
2. **樸素Siegel短核覆蓋（$\dim W^\perp\ge\lceil\log k\rceil$）**：誘餌座標反例$D=D_{\text{rigid}}\sqcup D_{\text{free}}$（`test_siegel_coverage_redteam.py`）證實高度$1$核向量可在$P_{\text{rigid}}$上恆為$0$。
3. **多維映射$B:P\to\mathbb{Z}^t$**：Cauchy與Schwarz使高度項因子$t$完全抵消且放大雜訊項$X$為$tX$（`audit_korsky_inequalities.py`）。
4. **短關係截斷（$k'<k$）**：直接破壞`card_class_le`的極大性矛盾。
5. **低能量集均勻隨機抽樣＋機率刪除**：Erdős與Turán稠密Sidon集（$n=151,k=12$）存活率跌至`47%`（`test_low_energy_and_gap_threshold.py`），為有限規模強烈警訊（高階$(4,3),(5,4)$碰撞爆炸）。
6. **小質數窗提升引理全域化**：單層高跳躍團簇可將質數門檻降至$p>k/M$，但均勻跨層分布使有效窗數$B_{\text{eff}}=\Theta(k)$，排除直接加總局部不等式（`test_small_prime_window_global.py`）。
7. **無高度$\mathbb{F}_p$行空間崩塌替代Cramer**：已證對所有質數$p$（含秩退化質數），$\eta_a\in\operatorname{rowspan}_{\mathbb{F}_p}(W)\implies p\mid\pi(\eta_a)$；抽象矩陣可對$(k,2k]$全體質數100%同步崩塌（註：`test_simultaneous_fp_collapse.py`中$D\not\subset P$，屬抽象矩陣證據），且$\log\prod_{k<p\le 2k}p\approx k\ll 2k\log k$。
- **另記（仿射Freiman警告）**：$\{1,2,3\}$（不容許）與$\{101,102,103\}$（容許）有完全相同的加性能量與等長關係，普通仿射Freiman同構不保異長碰撞。

---

## 4. 交換障礙與擊中數路線：已證明定理與兩大漸近反證

限制於正整數集$P$與基數最大容許集$D\subseteq P$（$d=|D|$）。對$x\in P\setminus D$定義壞表示集$\mathcal R_D(x)=\{\varepsilon\in\{-1,0,1\}^D\mid\sum\varepsilon_a a=x,\ \sum\varepsilon_a\ne 1\}$、擊中數$\tau_D(x)=\min\{|R|:R\subseteq D,\ (D\setminus R)\cup\{x\}\text{容許}\}$與單點交換族$X_u=\{x\in P\setminus D:(D\setminus\{u\})\cup\{x\}\text{容許}\}$。

### A. 已嚴格否證的兩個漸近猜想（原創證明，零外部定理）

1. **徹底否證線性單點交換界$|X_u|=O(d)$：存在無限族滿足$|X_u|=\Omega(d^2)$**（`scripts/test_parity_Xu_quadratic.py`）
   - **構造**：對充分大$q$，令$m=2q$、$N=q^2+q$、$L=\lfloor m^2/800\rfloor$，取偶數容許集$C=\{2(N-m+1),\dots,2N\}$、奇數區間$X=\{1,3,\dots,2L-1\}$，$P=C\cup X$，$D=C\cup\{1\}$（$d=m+1, u=1$）。
   - **證明要點**：
     1. 由奇偶性（模$2$），對所有$x\in X$，$C\cup\{x\}$皆容許，故$X\setminus\{1\}\subseteq X_1$，$|X_1|=L-1=\Omega(d^2)$。
     2. 任取容許$B=B_C\cup B_X\subseteq P$（$|B_C|=a,|B_X|=b$）：若$b\le 1$則$|B|\le m+1$；若$b\ge 2$且$a\ge 7m/8$，取$x_1\ne x_2\in B_X$、$y=(x_1+x_2)/2\le m^2/400$，對$B_C/2$取$r=\lfloor 3m/16\rfloor$用抽屜原理得$(r+2,r)$碰撞矛盾；若$b\ge 2$且$a<7m/8$，由初等Straus界$b^2\le 12L\le 12m^2/800$得$b<m/8$，故$|B|<m$。因此$\alpha(P)=m+1=|D|$嚴格成立。
   - **數值複驗**：$q=2,3,4,5$（$d=5,7,9,11$）精確最大合法$|X_u|/d^2$分別為`0.1600, 0.1633, 0.1728, 0.1818`。

2. **徹底否證總擊中負擔猜想$\mathcal T(P,D)=\sum_{x\in P\setminus D}(\tau_D(x)-1)\le d^2$：在區間上$\mathcal T(P,D)=\Omega(d^3)$**（`scripts/test_candidates_L_and_H.py`）
   - **構造**：對充分大$q$，$d=2q$、$N=q^2+q$、$P=\{1,\dots,N\}$、$D=\{q^2-q+1,\dots,q^2+q\}$（由Deshouillers與Freiman 1999，充分大$N$時嚴格基數最大）。
   - **強化尾界（已證）**：對所有$1\le t\le q-1$與$1\le x\le(q-t)^2$，取$r=q-t$，因$|S_r(D')|\ge q(q-t)+1$且跨度至多$q^2-t^2$，抽屜原理立得$\tau_D(x)>t$。求和得
     $$\mathcal T(P,D)\ge\sum_{t=1}^{q-1}(q-t)^2=\frac{d^3}{24}-\frac{d^2}{8}+\frac{d}{12}=\Omega(d^3).$$
   - **數值複驗**：$N=30,42,56,72$（$d=10,12,14,16$）精確$\mathcal T/d^2$為`0.5900, 0.7431, 0.9082, 1.0625`。

3. **否證固定$r_x^{\min}$層$O(1)$容許覆蓋**（`scripts/test_rxmin_layers_and_Xu.py`）：在$P=\{1,\dots,25\},D=[17..25]$上，單層$L_{d-2}=L_7$已吸收`15/16`（`93.8%`）外部點，覆蓋必耗$\Omega(d)$個容許集。

### B. 已證明的保留工具
- **引理A（刪除擊中判準）**：$(D\setminus R)\cup\{x\}$容許$\iff\forall\varepsilon\in\mathcal R_D(x),\ \operatorname{supp}(\varepsilon)\cap R\ne\varnothing$。
- **引理B與多點交換引理**：$|Y|=|R|+1$時$(D\setminus R)\cup Y$必不容許。
- **引理C（帶號和間隔合併）**：若$\delta(B_j)>\sum_{i<j}\sum_{b\in B_i}|b|$，則聯集帶號容許。
- **極小表示版$H_0$**：$\tau_D(x)\le r_x^{\min}+1$。
- **二項支撐計數**：$\#\{x>0:x\notin D,\ s_D(x)\le 2\}\le d(d-1)$。
- **平衡支撐標準化寬度界**：支撐在$F$內的平衡表示正外部點至多$\beta(F)$個。
- **剩餘類加法階引理**：若外部點皆同餘$r\pmod g$且$\operatorname{ord}_g(r)>d$，則至多$d$點。
- **多層占據定理**：對任意$r\ge 1$存在唯一最大$D$（$|D|=4r$）使$\Theta(d)$個純正$c$層同時存在且皆$\tau_D=2$。

---

## 5. 當前主戰場核心目標

既然「逐$u$線性界$|X_u|=O(d)$」與「加權總負擔$\mathcal T\le d^2$」皆已否證，剩餘兩條真正等價於主猜想的核心目標為：
1. **低擊中聯集界**：$U(P,D):=\left|\bigcup_{u\in D}X_u\right|\le C d^2$。
2. **高擊中不加權界**：$H_2(P,D):=\#\{x\in P\setminus D:\tau_D(x)\ge 2\}\le C d^2$。
