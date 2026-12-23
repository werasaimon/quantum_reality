# Кто проводит границу между A и B?

*[In English](QUESTION.en.md) · [Детям: загадка лампочек](KIDS.md)*

## Сначала часы

Представь, что внутри каждой волны есть стрелка. Как только включили время, она **крутится всегда**. Это и есть фаза.

Но саму стрелку не видно. Видно только, как светится точка, где встретились две волны.

![Две пары часов: при одинаковом ритме свет ровный, при разном мигает](clocks.gif)

- **Ритм одинаковый.** Обе стрелки крутятся, а разница стоит. Свет ровный, будто ничего не происходит.
- **Ритм разный.** Одна стрелка обгоняет другую, разница крутится. Свет мигает.

Поэтому изнутри мира видны **только разницы**. Ритм волны — это её энергия.

```lean
theorem only_difference_is_seen (first second t : ℝ) :
    seen first second t = 2 + 2 * Real.cos ((first - second) * t)
```

```lean
theorem still_iff_same_speed (first second : ℝ) :
    (∀ t, seen first second t = seen first second 0) ↔ first = second
```

По-русски: в яркость входит только разность ритмов, и картинка стоит ровно тогда, когда ритмы одинаковы.

## Много стрелок — одно вращение

Мир — не две стрелки, а много. Все вместе это **один вектор в многомерном пространстве**, и время его вращает. Вращение записывают унитарной матрицей $U$, а скорость ему задаёт гамильтониан $H$, то есть энергия:

```math
\Psi(t)=U(t)\,\Psi(0),\qquad U(t)=e^{-iHt/\hbar},\qquad \text{скорость стрелки}=\frac{E}{\hbar}
```

![Четыре стрелки с энергиями 1, 2, 3, 4; одна и та же матрица в осях энергии и в осях пикселей; светлая точка бежит по пикселям](rotation.gif)

- **Сверху.** Четыре стрелки. Энергия вдвое больше — стрелка вдвое быстрее.
- **Посередине.** Одна и та же матрица $U$. В осях энергии это просто четыре стрелки на диагонали. В осях пикселей те же стрелки перемешаны.
- **Снизу.** Стрелки обгоняют друг друга, и точка **бежит**. Движение — это разница ритмов.

**А импульс?** Это та же стрелка, но на шаге по месту: энергия — сколько она прокручивается за секунду, импульс — сколько за метр. У свободной частицы они связаны: $E=p^2/2m$.

```lean
noncomputable def turn (V : Matrix n n ℂ) (E : n → ℝ) (t : ℝ) : Matrix n n ℂ :=
  V * diagonal (fun i => hand (-E i) t) * star V
```

Здесь `V` — оси энергии, `E i` — скорость стрелки на оси `i`, $\hbar=1$. Доказано три вещи.

Вращение не меняет длину вектора, поэтому вероятности всегда дают в сумме 1:

```lean
theorem turn_is_unitary {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (E : n → ℝ) (t : ℝ) :
    turn V E t ∈ unitaryGroup n ℂ
```

Вращение равномерное: повернуть на `s`, потом на `t` — то же, что сразу на `s + t`:

```lean
theorem turn_add {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (E : n → ℝ) (s t : ℝ) :
    turn V E (s + t) = turn V E s * turn V E t
```

На каждой оси энергии вся большая матрица — просто одна стрелка:

```lean
theorem every_axis_is_a_clock {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (E : n → ℝ)
    (t : ℝ) (i : n) : turn V E t *ᵥ (fun j => V j i) = hand (-E i) t • fun j => V j i
```

## Теперь вопрос

Говорят: «частица A запутана с частицей B». Но в самом мире нет надписей «A» и «B». Есть один вектор. Чтобы сказать «запутаны», его сначала надо **разрезать** на две части. Разрежь иначе, и тот же самый вектор окажется незапутанным.

![Красный вектор стоит, крутится только разрез, запутанность меняется от 1 бита до 0](question.gif)

Красный вектор здесь не двигается. Крутится только разрез, а запутанность ходит от 1 бита до 0.

> **Вопрос.** Снаружи никого нет: есть только вектор мира $\Psi$ и закон его движения $H$. Что внутри выбирает разрез, и один ли он?

## Формулы и код

Под каждой формулой, которая проверена в Lean, стоит её код. Если кода нет, формула стандартная или сверена численно.

**Разрез** — унитарное отображение $U:\mathcal H\to\mathcal H_A\otimes\mathcal H_B$. В Lean это оси, подписанные парами «состояние A, состояние B». Амплитуды складываются в таблицу $M$:

```math
U|\Psi\rangle=\sum_{ij}M_{ij}\,|i\rangle_A|j\rangle_B
```

```lean
abbrev Cut (n E : Type*) [Fintype n] [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  OrthonormalBasis (n × n) ℂ E
```

```lean
noncomputable def table (cut : Cut n E) (Ψ : E) : Matrix n n ℂ := fun i j => cut.repr Ψ (i, j)
```

**Матрица плотности** части A — то, что видно, если не трогать B:

```math
\rho_A=\mathrm{Tr}_B\,U|\Psi\rangle\langle\Psi|U^\dagger=MM^\dagger
```

```lean
def shadow [Fintype b] [StarRing K] (M : Matrix a b K) : Matrix a a K := M * Mᴴ
```

**Энтропия фон Неймана** — сколько запутанности в этом разрезе, в битах:

```math
S(\rho_A)=-\mathrm{Tr}\,\rho_A\log_2\rho_A=-\sum_k p_k\log_2 p_k
```

**Разложение Шмидта** даёт те же $p_k$, это квадраты сингулярных чисел $M$:

```math
U|\Psi\rangle=\sum_k\sqrt{p_k}\,|a_k\rangle_A|b_k\rangle_B
```

**Части независимы**, когда таблица — столбец, умноженный на строку. Для двух кубитов это $\det M=0$. Иначе они **запутаны**:

```math
S=0\iff M_{ij}=\alpha_i\beta_j
```

```lean
def Independent (M : Matrix n n ℂ) : Prop :=
  ∃ column row : n → ℂ, M = vecMulVec column row
```

```lean
theorem independent_iff_det_eq_zero (M : Matrix (Fin 2) (Fin 2) K) :
    Independent M ↔ M.det = 0
```

```lean
theorem shadow_detects (M : Matrix (Fin 2) (Fin 2) K) :
    (shadow M).det = 0 ↔ Independent M
```

### Один вектор, разные разрезы

На анимации вектор всё время один, пара Белла:

```math
|\Psi\rangle=\frac{|00\rangle+|11\rangle}{\sqrt2}
```

Разрез повёрнут на $\theta$ в плоскости осей 00 и 11:

```math
U_\theta|\Psi\rangle=\cos\!\left(\tfrac{\pi}{4}-\theta\right)|00\rangle+\sin\!\left(\tfrac{\pi}{4}-\theta\right)|11\rangle
```

```math
S(\theta)=h\!\left(\cos^2\!\left(\tfrac{\pi}{4}-\theta\right)\right)
```

При $\theta=0$ получается 1 бит, при $\theta=45°$ — ноль. В Lean доказано для любого ненулевого вектора двух кубитов: есть разрез без запутанности и есть разрез с ней.

```math
h(p)=-p\log_2p-(1-p)\log_2(1-p)
```

```lean
theorem vector_does_not_decide [FiniteDimensional ℂ E] (size : Module.finrank ℂ E = 4)
    {Ψ : E} (hΨ : Ψ ≠ 0) :
    (∃ cut : Cut (Fin 2) E, Independent (table cut Ψ)) ∧
    (∃ cut : Cut (Fin 2) E, ¬ Independent (table cut Ψ))
```

### Время

Уравнение Шрёдингера:

```math
i\hbar\,\partial_t|\Psi\rangle=H|\Psi\rangle
```

Решение, где $H|k\rangle=E_k|k\rangle$. Каждая ось энергии — стрелка:

```math
|\Psi(t)\rangle=e^{-iHt/\hbar}|\Psi(0)\rangle=\sum_k c_k\,e^{-iE_kt/\hbar}|k\rangle
```

```lean
noncomputable def hand (speed t : ℝ) : ℂ := ⟨Real.cos (speed * t), Real.sin (speed * t)⟩
```

```lean
noncomputable def turn (V : Matrix n n ℂ) (E : n → ℝ) (t : ℝ) : Matrix n n ℂ :=
  V * diagonal (fun i => hand (-E i) t) * star V
```

```lean
theorem turn_is_unitary {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (E : n → ℝ) (t : ℝ) :
    turn V E t ∈ unitaryGroup n ℂ
```

**Волновая функция** — тот же вектор в осях места, $\varphi_k(x)=\langle x|k\rangle$:

```math
\psi(x,t)=\langle x|\Psi(t)\rangle=\sum_k c_k\,\varphi_k(x)\,e^{-iE_kt/\hbar}
```

Видна только яркость, а в неё входят только **разности** энергий. В Lean — случай двух волн:

```math
|\psi(x,t)|^2=\sum_{jk}c_j^*c_k\,\varphi_j^*(x)\varphi_k(x)\,e^{i(E_j-E_k)t/\hbar}
```

```lean
theorem only_difference_is_seen (first second t : ℝ) :
    seen first second t = 2 + 2 * Real.cos ((first - second) * t)
```

### Какие разрезы считать одинаковыми

Повороты внутри A, повороты внутри B и обмен A и B именами ничего не меняют:

```math
U'=(V_A\otimes V_B)\,U
```

```lean
def SameParts (first second : Cut n E) : Prop :=
  ∃ U ∈ unitaryGroup n ℂ, ∃ V ∈ unitaryGroup n ℂ,
    (∀ Ψ, table second Ψ = U * table first Ψ * V) ∨
    (∀ Ψ, table second Ψ = U * (table first Ψ)ᵀ * V)
```

```lean
theorem same_parts_same_answer {first second : Cut n E} (same : SameParts first second) (Ψ : E) :
    Independent (table first Ψ) ↔ Independent (table second Ψ)
```

### Одного закона мало

Пусть части не взаимодействуют:

```math
UHU^\dagger=H_A\otimes 1+1\otimes H_B
```

```lean
def Quiet (H : E → E) (cut : Cut n E) : Prop :=
  ∃ X Y : Matrix n n ℂ, ∀ Ψ, table cut (H Ψ) = X * table cut Ψ + table cut Ψ * Y
```

Перевернём знак у одной из четырёх осей энергии:

```math
C=\mathrm{diag}(1,1,1,-1)
```

Закон этого не заметит:

```math
[C,\,H_A\otimes1+1\otimes H_B]=0
```

Значит, разрез $CU$ ничем не хуже. А запутанность другая, при $|{+}\rangle=(|0\rangle+|1\rangle)/\sqrt2$:

```math
S(|{+}{+}\rangle)=0,\qquad S(C|{+}{+}\rangle)=1
```

```lean
def Chooses (criterion : Cut n E → Prop) : Prop :=
  ∃ cut, criterion cut ∧ ∀ other, criterion other → SameParts cut other
```

```lean
theorem quiet_does_not_choose (cut : Cut (Fin 2) E) (H : E → E) (x y : Fin 2 → ℂ)
    (levels : ∀ Ψ i j, table cut (H Ψ) i j = (x i + y j) * table cut Ψ i j) :
    ¬ Chooses (Quiet (n := Fin 2) H)
```

**Что остаётся без подписей.** Оси мира можно переименовать любым унитарным преобразованием. Если уровни не вырождены, от $H$ и $|\Psi\rangle$ остаётся только список:

```math
\{(E_k,\ |c_k|^2)\}
```

```lean
theorem only_speeds_and_lengths (c d : n → ℂ)
    (same : ∀ i, Complex.normSq (c i) = Complex.normSq (d i)) :
    ∃ W ∈ unitaryGroup n ℂ, W *ᵥ c = d ∧ ∀ (E : n → ℝ) (t : ℝ), W * turn 1 E t = turn 1 E t * W
```

### Одного имени хватает

Назовём **одну** величину $O$ и скажем: «она принадлежит A».

```math
UOU^\dagger=O_A\otimes 1
```

```lean
def BelongsToA (O : E → E) (cut : Cut n E) : Prop :=
  ∃ Z : Matrix n n ℂ, ∀ Ψ, table cut (O Ψ) = Z * table cut Ψ
```

Если части не взаимодействуют и $[H_A,O_A]\neq0$, для двух кубитов разрез уже **единственный**. Закон сам достраивает из $O$ все величины A:

```math
O,\ [H,O],\ [H,[H,O]],\ \dots\ \longrightarrow\ M_2\otimes 1
```

*Почему.* $O_A$ и $[H_A,O_A]$ не коммутируют, а две такие величины порождают все матрицы $2\times2$. Все величины A известны, значит, известна и B: это всё, что с ними коммутирует. Доказано в Lean для эрмитовых $H$ и $O$:

```lean
def Physical (O : E → E) : Prop := ∀ Φ Ψ, inner (𝕜 := ℂ) (O Φ) Ψ = inner (𝕜 := ℂ) Φ (O Ψ)
```

```lean
theorem one_name_chooses {H O : E → E} (physicalH : Physical H) (physicalO : Physical O)
    (changes : ∃ Ψ, H (O Ψ) ≠ O (H Ψ)) {cut : Cut (Fin 2) E}
    (quiet : Quiet H cut) (name : BelongsToA O cut) :
    Chooses fun other : Cut (Fin 2) E => Quiet H other ∧ BelongsToA O other
```

```lean
theorem one_name_is_possible (cut : Cut (Fin 2) E) :
    ∃ H O : E → E, Physical H ∧ Physical O ∧ (∃ Ψ, H (O Ψ) ≠ O (H Ψ)) ∧
      Quiet H cut ∧ BelongsToA O cut
```

Последняя теорема проверяет, что условия выполнимы: такие $H$ и $O$ есть в любом разрезе.

### Без имён мир застывает

Пусть правило выбирает разрез $U$ только из $H$ и $|\Psi\rangle$ и не знает, как подписаны оси. Время крутит вектор, а разрез крутится вместе с ним. Тогда запутанность **никогда не меняется**:

```math
U_t\,|\Psi(t)\rangle\sim U_0\,|\Psi(0)\rangle\quad\Rightarrow\quad S(t)=S(0)
```

В мире, где что-то происходит, нужно хотя бы одно имя. В Lean доказано, что не меняется ответ «запутаны или нет». Это частный случай [теоремы Стойки](https://arxiv.org/abs/2102.08620). О том же раньше писал Швиндт: [«Ничего не происходит во Вселенной…»](https://arxiv.org/abs/1210.8447).

```lean
def Unnoticed (H : E → E) (W : E ≃ₗᵢ[ℂ] E) : Prop := ∀ Φ, W (H Φ) = H (W Φ)
```

```lean
def Nameless (H : E → E) (rule : E → Cut n E) (Ψ : E) : Prop :=
  ∀ W, Unnoticed H W → SameParts ((rule Ψ).map W) (rule (W Ψ))
```

```lean
theorem rule_without_names_freezes {H : E → E} {rule : E → Cut n E} {Ψ : E}
    (nameless : Nameless H rule Ψ) {W : E ≃ₗᵢ[ℂ] E} (unnoticed : Unnoticed H W) :
    Independent (table (rule (W Ψ)) (W Ψ)) ↔ Independent (table (rule Ψ) Ψ)
```

```lean
theorem nameless_rule_exists {ι : Type*} [Fintype ι] [DecidableEq ι] {H : E → E}
    (axes : OrthonormalBasis ι ℂ E) {energy : ι → ℂ} (different : Function.Injective energy)
    (law : ∀ Φ i, axes.repr (H Φ) i = energy i * axes.repr Φ i) {Ψ : E}
    (alive : ∀ i, axes.repr Ψ i ≠ 0) (cut : Cut n E) :
    ∃ rule : E → Cut n E, rule Ψ = cut ∧ Nameless H rule Ψ
```

Последняя теорема проверяет, что мы не говорим о пустом месте: такие правила существуют, причём с любым начальным разрезом. Значит, сами они ничего не выбирают.

## Точный вопрос

Обычно части взаимодействуют:

```math
UHU^\dagger=H_A\otimes 1+1\otimes H_B+H_{AB}
```

Тогда закон разносит $O$ по всему миру, и прежнее рассуждение не работает. Для двух кубитов **двух** имён хватает всегда: две некоммутирующие величины сами порождают все величины A, закон не нужен. Ноль имён не годится. Остаётся одно.

> **Части взаимодействуют. Есть ли естественное правило, по которому $H$, $|\Psi\rangle$ и всего одна названная величина $O$ выбирают единственный разрез? Например, тот, где $O$ принадлежит A, а взаимодействие $H_{AB}$ самое слабое?**

```mermaid
flowchart TD
    Q["Что выбирает разрез?"] --> V["только вектор"] --> N1["мало"]
    Q --> L["части не взаимодействуют"] --> N2["мало"]
    Q --> O["то же + одно имя"] --> Y["хватает (2 кубита)"]
    Q --> I["части взаимодействуют"] --> W["вопрос"]
```

## Что уже известно

Эти четыре работы прочитал ИИ-помощник.

- **Занарди, Лидар, Ллойд:** разрез [задают доступные величины](https://arxiv.org/abs/quant-ph/0308043). Наш пример с парой Белла у них уже есть. Каждой части они дают сразу весь набор её величин и не спрашивают, скольких хватит.
- **Котлер, Пенингтон, Ранард:** если есть разрез с локальным законом, [набор энергий почти всегда его задаёт](https://arxiv.org/abs/1702.06142). Разрезы, которые закон не различает, они считают одинаковыми. Если частей всего две, их условие локальности ничего не требует.
- **Кэрролл:** мир — [это просто вектор](https://arxiv.org/abs/2103.09780). Разрез он предлагает искать такой, где запутанность растёт медленнее всего.
- **Стойка:** из одних $H$ и $\Psi$ [нельзя получить единственный разрез](https://arxiv.org/abs/2102.08620), который видит, что состояние меняется. Надо добавить физический смысл хотя бы некоторым величинам.

Значит, на вопрос «а если ничего не называть?» ответ уже есть. Про **одно** имя мы в этих четырёх работах ответа не нашли. В других он может быть.

Мы не утверждаем, что наши теоремы новые. Доказательства писались с помощью ИИ и проверены Lean. Лежат в [`proofs/Clocks.lean`](../proofs/Clocks.lean) и [`proofs/Split.lean`](../proofs/Split.lean).

## Источники

**Прочитаны ИИ-помощником целиком**

- P. Zanardi, D. A. Lidar, S. Lloyd. [Quantum tensor product structures are observable induced](https://arxiv.org/abs/quant-ph/0308043). Phys. Rev. Lett. 92, 060402 (2004).
- J. S. Cotler, G. R. Penington, D. H. Ranard. [Locality from the spectrum](https://arxiv.org/abs/1702.06142). Commun. Math. Phys. 368, 1267 (2019).
- S. M. Carroll. [Reality as a vector in Hilbert space](https://arxiv.org/abs/2103.09780). 2021.
- O. C. Stoica. [3D-space and the preferred basis cannot uniquely emerge from the quantum structure](https://arxiv.org/abs/2102.08620). Adv. Theor. Math. Phys. 26, 3895 (2022).

**Прочитана только аннотация**

- J.-M. Schwindt. [Nothing happens in the Universe of the Everett Interpretation](https://arxiv.org/abs/1210.8447). 2012.
- S. M. Carroll, A. Singh. [Quantum mereology: Factorizing Hilbert space into subsystems with quasiclassical dynamics](https://arxiv.org/abs/2005.12938). Phys. Rev. A 103, 022213 (2021).
- O. C. Stoica. [Does the Hamiltonian determine the tensor product structure and the 3d space?](https://arxiv.org/abs/2401.01793). 2024.

**Классика, откуда взяты понятия. Сами работы не читали**

- E. Schmidt. [Zur Theorie der linearen und nichtlinearen Integralgleichungen](https://doi.org/10.1007/BF01449770). Math. Ann. 63, 433 (1907). *разложение Шмидта*
- E. Schrödinger. [An undulatory theory of the mechanics of atoms and molecules](https://doi.org/10.1103/PhysRev.28.1049). Phys. Rev. 28, 1049 (1926). *волновая функция и её уравнение*
- J. von Neumann. [Mathematical Foundations of Quantum Mechanics](https://doi.org/10.1515/9781400889921). 1932; Princeton (2018). *матрица плотности и энтропия*
- E. Schrödinger. [Discussion of probability relations between separated systems](https://doi.org/10.1017/S0305004100013554). Math. Proc. Camb. Philos. Soc. 31, 555 (1935). *само слово «запутанность»*
- C. E. Shannon. [A mathematical theory of communication](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x). Bell Syst. Tech. J. 27, 379 (1948). *биты*
- J. S. Bell. [On the Einstein Podolsky Rosen paradox](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195). Physics 1, 195 (1964). *запутанные пары*

**Инструменты**

- L. de Moura, S. Ullrich. [The Lean 4 theorem prover and programming language](https://doi.org/10.1007/978-3-030-79876-5_37). 2021.
- The mathlib Community. [The Lean mathematical library](https://doi.org/10.1145/3372885.3373824). 2020.
