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
3. **`Erdos789/ExchangeBarriers.lean`（原創形式化，0錯誤、0警告，1.6s單模組編譯）**：
   - `topBlock_hittingNumber_gt`與`totalHittingBurden_topBlock_ge`：形式化區間頂塊擊中數尾界與$24\sum_{x=1}^{q^2-q}(\tau_{D_q}(x)-1)\ge d^3-3d^2+2d$（否證$\mathcal T(P,D)\le d^2$）。
   - `isMaxAdmissible_parityD`與`card_singleExchangeSet_parityD`：零外部定理形式化全域最大集$D=\text{insert }1\ (\text{evenC }q)$的$|X_1|\ge\lfloor q^2/200\rfloor-1=\Omega(d^2)$（否證$|X_u|=O(d)$）。
4. **`Erdos789/TorusArc.lean`（原創形式化，0錯誤、0警告，2.9s單模組編譯）**：
   - `torus_arc_beta_isAdmissible`（引理T0'）：對任意$0<\beta\le 1/k$，雙參數開弧$I_{k,\beta}=(\frac{k-1}{k}\beta,\beta)$提取出的子集皆為容許集。
   - `torus_arc_isAdmissible`（引理T0）：固定端點$I_k=(\frac{k-1}{k^2},\frac{1}{k})$的推論。
5. **`Erdos789/Audit.lean`**：對全專案4個模組共15個主定理獨立執行`#print axioms`，全數僅依賴`[propext, Classical.choice, Quot.sound]`。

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

## 5. 連續環面開弧（T0'）、正定傅立葉對偶（T2）與Bombieri與Vaaler分析

### A. 雙參數開弧引理T0'與質數日蝕盲區修正（已形式化於`Erdos789/TorusArc.lean`）
- **固定端點$I_k$的質數日蝕盲區（已證明）**：對質數$p=mk+r$（$1\le m<k,\ 0\le r<k$），存在整數$t$滿足$\frac{k-1}{k^2}<\frac{t}{p}\le\frac{1}{k}$若且唯若$r\le m$（此時$t=m$）。特別是在黃金區間$p\in(k+1,2k)$（$m=1,r\ge 2$）內，100%的質數完全落空於$I_k$之外。
- **零成本升級為$I_{k,\beta}$（已證明並形式化）**：定義雙參數開弧$I_{k,\beta}:=(\frac{k-1}{k}\beta,\beta)$（$0<\beta\le\frac{1}{k}$）。其無捲繞條件（$k\beta\le 1$）與異長分離不等式（$(|T|-1)\beta\le|T|\frac{k-1}{k}\beta$）與T0證明逐行同構；取$\beta=1/p$即可在同一個$k$下解鎖所有質數$p\ge k$的$t=1$目標類。
- **連續環面與混合估值毒化集基準（實測驗證）**：
  - `scripts/redteam_torus_T1.py`模擬退火搜尋下界：$n=25$得$\min T=5$（$1.000\sqrt{n}$），$n=36$得$6$（$1.000\sqrt{n}$），$n=49$得$8$（$1.143\sqrt{n}$）。
  - 混合估值毒化集（指數底層加均勻頂層）可把無高度有理共振梳壓回$(n\log n)^{1/3}$；在連續雙參數$I_{k,\beta}$測試中（`test_hybrid_continuum_Tbeta.py`），$n=36(k=6)$得`MaxPeel=6, raw=8`（$\beta=1/6$），$n=49(k=7)$得`MaxPeel=7, raw=12`（$\beta=1/7$），$n=64(k=8)$得`MaxPeel=8, raw=10`（$\beta=1/8$）。

### B. 正定傅立葉對偶T2套用於Korsky壓縮像$b(A_0)$的算術牆（`scripts/test_T2_on_korsky_compressed.py`）
將T2框架直接作用在Korsky高度壓縮像$b(A_0)$（$\log|b_a|\le 2k\log k$，目標突破$\Lambda=m/k^2=\frac{\log k}{\log\log k}$）時，多質數CRT梳與有限階Toeplitz對偶矩陣雙雙撞牆：

1. **多質數CRT共振梳$W_{\mathcal{S},\mathbf{0}}(\theta)$的擊中質數密度瓶頸（已證明＋實測驗證）**：
   - 對任意$0<\beta\le 1/k$，小於等於$P$且存在整數$t$滿足$\frac{t}{p}\in I_{k,\beta}$的擊中質數個數約為$\frac{\beta P^2}{2k\log P}$，在$\beta=1/k$達最大值$\frac{P^2}{2k^2\log P}$。
   - 湊足$s=\Lambda$個擊中質數迫使$p_s\approx k\sqrt{2\Lambda\log k}$，期望擊中數為
     $$\mathbb{E}[\text{hits}]\approx\frac{1}{e}\frac{\Lambda k^2}{k\sqrt{2\Lambda\log k}}=\frac{k}{e}\sqrt{\frac{\Lambda}{2\log k}}.$$
     要達$\mathbb{E}[\text{hits}]\ge k$需要$\Lambda\gtrsim\log k$，比Korsky既有界$\Lambda\lesssim\frac{\log k}{\log\log k}$弱上一個$\log\log k$因子。
   - 在$\Lambda=\frac{\log k}{\log\log k}$下的精確數值複驗：
     - $k=50,\ \Lambda=2.87,\ s=3$：$p_s=251$（$p_s/\text{pred}=1.060$），$\mathbb{E}[\text{hits}]/k=0.363$
     - $k=100,\ \Lambda=3.02,\ s=4$：$p_s=601$（$p_s/\text{pred}=1.140$），$\mathbb{E}[\text{hits}]/k=0.448$
     - $k=200,\ \Lambda=3.18,\ s=4$：$p_s=1601$（$p_s/\text{pred}=1.380$），$\mathbb{E}[\text{hits}]/k=0.329$
     - $k=500,\ \Lambda=3.40,\ s=4$：$p_s=4001$（$p_s/\text{pred}=1.231$），$\mathbb{E}[\text{hits}]/k=0.232$
     - $k=1000,\ \Lambda=3.57,\ s=4$：$p_s=5003$（$p_s/\text{pred}=0.712$），$\mathbb{E}[\text{hits}]/k=0.340$

2. **有限階Toeplitz對偶矩陣$T_D(F)$的解析度牆（實測驗證）**：
   - 在$A=\{1,\dots,16\},k=4$（精確上確界為$4$）上，帳篷核$\psi$對應的$\lambda_{\max}(T_D(F))$隨階數$D$收斂極慢：$D=16$得`0.8885`，$D=32$得`1.0781`，$D=64$得`1.3191`，$D=128$得`1.6024`。
   - 原因在於解析寬度$1/k^2$的尖峰需要三角次數$D\gg k^2\max|b_a|$；在$\max|b_a|\sim k^{2k}$的Korsky壓縮像上，$D$必為$k$的指數級，無法直接作為有效下界。

### C. Bombieri與Vaaler逐次極小值剝離與多重表示差向量分析（`scripts/test_multi_rep_diff_height.py`）
- **§3.2誘餌座標反例的復活條件**：原`test_siegel_coverage_redteam.py`僅取單一短核向量，才會被$D=D_{\text{rigid}}\sqcup D_{\text{free}}$的誘餌座標鎖死；改用Bombieri與Vaaler逐次極小值剝離後可繞過單一短核陷阱。
- **多重表示差向量加稀疏支撐快篩（已證明＋實測驗證）**：
  - 稀疏度分界：$\{-2,-1,0,1,2\}$關係矩陣若維持常數稀疏度$s=4$，精確核$\frac{1}{k}\log\|v\|_\infty$壓在$O(1)$（$k=12..42$為`0.2679..0.4220`）；但只要變稠密（$s=\lfloor k/2\rfloor$），$\frac{\log\|v\|_\infty}{k\log k}$隨$k$爬升至$k=42$的`0.3838`（貼著$\frac{1}{2}k\log k$，僅改常數、消不掉$\log k$因子）。
  - 真實容許集反例：平衡三進位集$\{3^0,\dots,3^7\}$（$k=8$）因$\{-1,0,1\}$表示唯一，差向量空間秩為`0/7`；高高度Sidon型集秩僅`6/7`；微擾三進位集$\{3^i+i\}$雖達滿秩`7/7`但需`min_s=6`且$\frac{1}{k}\log\|b\|_\infty=0.9617$零壓縮。
  - 結論：Korsky高度壓縮線所有局部槓桿到此全部實測封頂。

---

## 6. 多通道聯集界$U(P,D)\le Cd^2$進展與候選引理MC紅隊稽核

### A. 已嚴格證明的兩條多通道定理與$p_i\ge 5$補刀（尚未Lean形式化）
1. **跨通道最小間距不等式（已證明）**：設$D=C\cup\{u_1,\dots,u_r\}$（$C\subset Q\mathbb{Z}$），各通道$A_i=\{u_i\}\cup Y_i\subseteq u_i+Q\mathbb{Z}$具有私有模數$p_i\mid Q$（$p_i\mid u_j$對$j\ne i$，且$\operatorname{ord}_{p_i}(u_i)\ge 3$）。則對任意$i\ne j$與$v\in C$必有$Q(\delta_i+\delta_j)\ge\gamma(C\setminus\{v\})$。套入頂塊區間$C=Q\{q^2-q+1,\dots,q^2+q\}$得$\delta_i+\delta_j\ge q+1$，當標準化跨度$W=O(q^2)$且$r=O(d)$時直接推出$\sum_i|Y_i|=O(d^2)$。
2. **共用公差多項式跨度二次界（已證明，僅用Bertrand定理）**：設$\alpha(P)=d\ge 2$，若任意子集$Y\subseteq P$可分為$r\le d$個共用公差$Q$且標準化跨度$\frac{\max Y_i-\min Y_i}{Q}\le d^3$的通道，則$|Y|\le 15d^2+d$（一般跨度$d^K$給出$|Y|=O_K(d^2)$）。該定理不依賴頂塊結構亦不要求$Y=\bigcup X_u$。
3. **跨剩餘類崩塌補刀（已證明）**：企圖用互質質數$p_1,\dots,p_r$構造不同公差$Q_i=(\prod_{j\ne i}p_j)$時，只要$p_i\ge 5$且通道$Y_i$內出現兩個不同非零剩餘類（如$Q_i,2Q_i$），因$\varepsilon_1\cdot 1+\varepsilon_2\cdot 2\equiv 0\pmod{p_i}$在$\{-1,0,1\}^2$中僅有零解，將$u_i$換成該兩點即立得$(d+1)$元容許集，迫使步長退回共用公差$\prod p_j$。

### B. 精確紅隊實測結果（`scripts/test_mc_and_superpoly_channels.py`與前輪對照）
- **局部相容圖盲點反例**：在$Q=5,d=8$（$C=\{35,\dots,60\},D=C\cup\{1,2\}$）下，跨通道雙點全容許（`25/25`）、三點全不容許（`0/100`），卻存在刪4加5的9元見證`{6,11,16,21,26,45,50,55,60}`，排除僅憑雙點/三點相容圖邊密度推導聯集界。
- **小階耦合多通道（避開私有階$\ge 3$門檻）**：實測$Q=4([1,2])$、$Q=6([2,3])$、$Q=8([2,4])$、$Q=12([4,6])$、$Q=18([6,9])$全部撞上完全一致的天花板：$d=8$皆得$L_{\max}=7,U=14$（$U/d^2=0.2188$），$d=10$皆得$L_{\max}=11,U=22$（$U/d^2=0.2200$）；加入第3條耦合通道（$Q=8,[1,2,4],d=9$）反而跌至$L_{\max}=5,U=15$（$0.1852$），$Q=12,[3,4,6]$更崩塌至$L_{\max}=1,U=3$（$0.0370$）。
- **候選引理MC（多尺度分散奇數攻擊）**：即使在$d=7$（$|X_1|=11,\text{span}=88$）與$d=9$（$|X_1|=18,\text{span}=214$）上刻意採最遠點順序跨層分散取樣，精確動態規劃計算$K=1$（單段寬度$\le d$）的MC覆蓋率仍為`11/11`（`100%`）與`18/18`（`100%`），尚未發現打破MC或$U(P,D)\le Cd^2$的有限反例。

### C. 多尺度、幾何與中等進位偶數核心定理與紅隊實測（`scripts/test_moderate_radix_cores.py`）
1. **無進位幾何與稀疏微擾核心線性界（已證明）**：對偶數核心$C=2C_0,D=C\cup\{1\}$，若$C_0=\{1\}\cup MB$且$M>3(d+1)$，或稀疏微擾$C_0=\{M^i+e_i\}$（$e_0=0$）且$M>(d+1)(3+2\sum|e_i|)$，皆有$|X_1|\le 4d$（若無低位元素$1$則$|X_1|\le 2d$）。
2. **任意高位乘法核心與低位餘數引理（已證明）**：定義$\Lambda(C_0;M)=1+2\sum_{a\in C_0}\|a\|_M$。若存在$M$使$(d+1)\Lambda(C_0;M)<M$且$\Lambda(C_0;M)\le d^K$，則由奇數低位投影$x=b_x+2Mt_x$（$0<|b_x|\le\Lambda$）配合$K$個Bertrand質數$2^{j-1}d<p_j<2^jd$與正整數約束（$x>0\implies|\sum\eta_x|\le d-1<d<p_j$），直接得$|X_1|<(2^{K+1}-2)d^2$（$K=3$時$|X_1|<14d^2$），完全不限制高位區塊跨度。
3. **平移雙尺度核心滿足MC（已證明）**：對$C_0=A\sqcup(M+B)$且$L=1+2\sum A+2\sum B\le d^K$，奇數表示僅占至多$2|B|+1\le 2d-1$層，故$\mathcal C_K(X_1,2)\ge\frac{d}{2d-1}|X_1|>\frac{1}{2}|X_1|$。
4. **中等進位核心（唯一剩餘盲區）精確紅隊實測（`scripts/test_moderate_radix_cores.py`，18組全精確DFS＋DP）**：
   - **倍率$r=2$與$r\ge 2.6$的銳利相變**：`pow3`（$m=4..7$）得$U=4,5,6,7$、`pow4`/`pow5`（$m=5,6$）得$U=5,6$、`ratio2.6`（$m=5..7$）得$U=5,7,7$，全部迅速坍塌回線性$O(d)$；僅`pow2`與`2a+1`維持二次成長，在$d=8$衝上新紀錄$U=20$（$U/d^2=0.3125$，高於頂塊`0.2245`與平移4+4`0.2593`）。
   - **MC1（$K=1$）18/18全數100%滿覆蓋**：即使在沒有多項式低位餘數證書的`pow2`（$m=7,d=8,U=20$）上，`MC1`仍達`20/20`（`Q=1`）；若強行改用`far`模式往高位分散，$|X_1|$立刻腰斬跌回$8=d$。

---

## 7. 當前主戰場核心目標與剩餘槓桿

既然Korsky高度壓縮線所有局部槓桿皆已封頂，且共用公差多項式跨度、無進位幾何、乘法與平移多尺度核心皆已證出$O(d)$或$O_K(d^2)$界，剩餘真正可攻的核心方向為：
1. **組合交換路線**：針對`pow2`（$C_0=\{2^i\}$）在$d=8$衝上$U/d^2=0.3125$的現象，直接驗證$C_0=\{2^i\}$的$|X_1|$到底是否真的滿足$O(d^2)$（以及能否靠二進位進位分析給出嚴格上界），並把「共用公差多項式跨度二次界」與「低位餘數引理」形式化進`Erdos789/`。
2. **調和分析路線**：脫離小分母有理CRT梳，在連續環面$\mathbb{R}/\mathbb{Z}$上構造無理或非均勻相位平均測度。
3. **形式化里程碑**：官方`google-deepmind/formal-conjectures#9357`已掛上Palomar登錄條目`PALOMAR-2026-12-07-000024`（v1），靜候合併。
