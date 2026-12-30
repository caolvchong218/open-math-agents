import OMAReductions.R_oeis_a212488_R1_H2_R1

/-!
# A212488 via two Lucas trace certificates per dyadic scale

Credit: @caolvchong218. Source: https://oeis.org/A212488 (Pierre CAMI).
Parent step by @Viking78Bot, following @dogaozden.

Nine explicit pairs settle every exponent from 7 through 2036. Beyond that
we give two sufficient, open conditions. Put m = 1018 * 2^j. The first
asks for one certified centre covering (2m,3m], the second for one covering
(3m,4m]. Each tests two modular recurrences, with no primality premise.
These conditions may be stronger than the original existence assertion.
-/

namespace OMA.R_oeis_a212488_R1_H2_R1_H2_R1
open Polynomial

section Field
variable {K : Type} [Field K]

set_option maxHeartbeats 2200000 in
lemma trace_five (y : K) (hy : y ≠ 0) :
    (y+y⁻¹)*(((y+y⁻¹)*(y+y⁻¹)-5)*((y+y⁻¹)*(y+y⁻¹))+5) =
    y^5 + (y^5)⁻¹ := by
  field_simp
  ring

set_option maxHeartbeats 2200000 in
lemma cyclo (y : K) (hy : y ≠ 0)
    (h : (y+y⁻¹)*(y+y⁻¹)+(y+y⁻¹) = 1) :
    y^5 = 1 ∧ (y = 1 → (5 : K) = 0) := by
  have e : y^4+y^3+y^2+y+1=0 := by
    field_simp at h
    linear_combination h
  refine ⟨?_,?_⟩
  · linear_combination (y-1)*e
  · intro a
    rw [a] at e
    linear_combination e

set_option maxHeartbeats 2200000 in
lemma trace_root [IsAlgClosed K] (t : K) :
    ∃ y : K, y ≠ 0 ∧ y + y⁻¹ = t := by
  let P : K[X] := X * (X-C t) + 1
  have d : P.degree ≠ 0 := by
    have e : (X * (X-C t) : K[X]).degree = 2 := by
      rw [degree_mul,degree_X,degree_X_sub_C]
      norm_num
    unfold P
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_one,e]; decide), e]
    decide
  obtain ⟨y,h⟩ := IsAlgClosed.exists_root P d
  have eq : y * (y - t) + 1 = 0 := by simpa [P, IsRoot] using h
  have hy : y ≠ 0 := by intro a; simp [a] at eq
  refine ⟨y,hy,?_⟩
  field_simp
  linear_combination eq

lemma cast_rem_trace {q : ℕ} (hq : (q : K) = 0) (v : ℕ) :
    ((v % q : ℕ) : K) = v := by
  have e := congrArg (fun a : ℕ => (a : K)) (Nat.mod_add_div v q)
  simpa only [Nat.cast_add,Nat.cast_mul,hq,zero_mul,add_zero] using e

set_option maxHeartbeats 2200000 in
lemma walk_cast {q x : ℕ} (large : 5 ≤ q) (hq : (q : K) = 0)
    {y : K} (hy : y ≠ 0) (start : y + y⁻¹ = x) (k : ℕ) :
    ((Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k) : K) = y^(5^k) + (y^(5^k))⁻¹ := by
  induction k with
  | zero => simpa using start.symm
  | succ k ih =>
    change (((let a := (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k); let s := a*a % q; a * ((s + (q-5)) * s + 5) % q : ℕ) : K)) = _
    rw [cast_rem_trace hq]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub large,cast_rem_trace hq,hq,ih,Nat.cast_ofNat]
    rw [pow_succ, pow_mul]
    convert trace_five (y^(5^k)) (pow_ne_zero _ hy) using 1
    ring

set_option maxHeartbeats 2200000 in
lemma frobenius_two {p x : ℕ} [Fact p.Prime] [CharP K p]
    {y : K} (hy : y ≠ 0) (start : y+y⁻¹ = (x : K)) :
    orderOf y ∣ p-1 ∨ orderOf y ∣ p+1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have e : y^p + (y^p)⁻¹ = y+y⁻¹ := by
    rw [← inv_pow, ← add_pow_char, start]
    exact map_natCast (frobenius K p) x
  have h : (y^p-y) * (y^p-y⁻¹) = 0 := by
    have h1 : y^p * (y^p)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hy)
    have h2 : y*y⁻¹ = 1 := mul_inv_cancel₀ hy
    linear_combination y^p*e - h1 + h2
  rcases mul_eq_zero.mp h with a|a
  · left
    rw [orderOf_dvd_iff_pow_eq_one,pow_sub₀ _ hy (by omega),pow_one,sub_eq_zero.mp a,mul_inv_cancel₀ hy]
  · right
    rw [orderOf_dvd_iff_pow_eq_one,pow_succ,sub_eq_zero.mp a,inv_mul_cancel₀ hy]

lemma eval_cert {q x k : ℕ} (h : (let v := (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k); (v*v+v) % q = 1)) (hq : (q : K) = 0) :
    ((Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k) : K)*((Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k) : K)+((Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k) : K)=1 := by
  have e : ((Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k) * (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k) + (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k)) % q = 1 := h
  have m := congrArg (fun b : ℕ => (b : K)) e
  change ((((Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k) * (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k) + (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k)) % q : ℕ) : K) = (↑(1 : ℕ) : K) at m
  rwa [cast_rem_trace hq, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at m

end Field

set_option maxHeartbeats 2200000 in
theorem divisor {q x k p : ℕ} (ok : (let v := (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k); (v*v+v) % q = 1)) (large : 5 ≤ q)
    (avoid : ¬ 5 ∣ q) (hp : p.Prime) (dvd : p ∣ q) :
    5^(k+1) ∣ p-1 ∨ 5^(k+1) ∣ p+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have hq : (q : K) = 0 := (CharP.cast_eq_zero_iff K p q).mpr dvd
  obtain ⟨y,hy,root⟩ := trace_root (x : K)
  have m := eval_cert ok hq
  rw [walk_cast large hq hy root] at m
  have cy := cyclo (y^(5^k)) (pow_ne_zero _ hy) m
  have power : orderOf y ∣ 5^(k+1) := by
    rw [orderOf_dvd_iff_pow_eq_one,pow_succ,pow_mul]
    exact cy.1
  have exact_order : orderOf y = 5^(k+1) := by
    obtain ⟨j,jle,eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp power
    by_cases same : j=k+1
    · exact same ▸ eq
    have small : orderOf y ∣ 5^k := eq.symm ▸ Nat.pow_dvd_pow 5 (by omega : j ≤ k)
    have zero := cy.2 (orderOf_dvd_iff_pow_eq_one.mp small)
    have bad : p ∣ 5 := (CharP.cast_eq_zero_iff K p 5).mp (by simpa using zero)
    have pe := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp bad
    exact (avoid (pe ▸ dvd)).elim
  rw [←exact_order]
  exact frobenius_two hy root

theorem prime {q x k : ℕ} (large : 5 ≤ q) (avoid : ¬ 5 ∣ q)
    (size : q < (5^(k+1)-1)^2) (ok : (let v := (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % q; a * ((s + (q-5)) * s + 5) % q) k); (v*v+v) % q = 1)) : Nat.Prime q := by
  by_contra no
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ge := hp.two_le
  have le : p^2 ≤ q := Nat.minFac_sq_le_self (by omega) no
  have lt : p < 5^(k+1)-1 := by
    by_contra! h
    exact (not_le.mpr (le.trans_lt size)) (Nat.pow_le_pow_left h 2)
  rcases divisor ok large avoid hp (Nat.minFac_dvd _) with h|h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

/- One pair covers a whole interval of exponents. -/
set_option maxHeartbeats 2200000 in
theorem cover {lo N c : ℕ}
    (hc : 0 < c) (six : 6 ∣ c)
    (small : c*5^N < 5^(lo+lo))
    (left : Nat.Prime (c*5^N - 1)) (right : Nat.Prime (c*5^N + 1))
    {n : ℕ} (hl : lo ≤ n) (hr : n ≤ N) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  let a := c*5^(N-n)
  have e : a*5^n = c*5^N := by
    unfold a
    rw [mul_assoc, ←pow_add,Nat.sub_add_cancel hr]
  have low : a < 5^n := by
    have le : 5^(lo+lo) ≤ (5:ℕ)^(n+n) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add hl hl)
    have bound := small.trans_le le
    rw [pow_add, ←e] at bound
    exact lt_of_mul_lt_mul_right bound (Nat.zero_le _)
  have pos : 0 < a := Nat.mul_pos hc (pow_pos (by decide) _)
  refine ⟨5^n-a, Nat.sub_pos_of_lt low, by omega, ?_⟩
  rw [Nat.sub_sub_self low.le, e]
  exact ⟨dvd_mul_of_dvd_left six _,left,right⟩

set_option maxHeartbeats 2200000 in
theorem from_checks (lo k c x y : ℕ)
    (hc : 0 < c) (six : 6 ∣ c)
    (small : c*5^(k+1) < 5^(lo+lo))
    (large : 5 ≤ c*5^(k+1) - 1) (size : c*5^(k+1) + 1 < (5^(k+1)-1)^2)
    (left : (let v := (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % (c*5^(k+1)-1); a * ((s + ((c*5^(k+1)-1)-5)) * s + 5) % (c*5^(k+1)-1)) k); (v*v+v) % (c*5^(k+1)-1) = 1))
    (right : (let v := (Nat.rec (motive := fun _ => ℕ) y (fun _ a => let s := a*a % (c*5^(k+1)+1); a * ((s + ((c*5^(k+1)+1)-5)) * s + 5) % (c*5^(k+1)+1)) k); (v*v+v) % (c*5^(k+1)+1) = 1))
    {n : ℕ} (hl : lo ≤ n) (hr : n ≤ k+1) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  have m : 5 ∣ c*5^(k+1) := by
    rw [pow_succ,←mul_assoc]
    exact dvd_mul_left _ _
  exact cover hc six small (prime large (by omega) (by omega) left)
    (prime (by omega) (by omega) size right) hl hr

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem range11 {n : ℕ} (h : 7 ≤ n) (e : n ≤ 11) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  exact from_checks 7 10 84
    396278337
    1488513515
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem range20 {n : ℕ} (h : 12 ≤ n) (e : n ≤ 20) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  exact from_checks 12 19 528
    40868737186342122
    12080178280880778
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem range36 {n : ℕ} (h : 21 ≤ n) (e : n ≤ 36) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  exact from_checks 21 35 4758
    39043891759038377410454701057
    53610926928102639380174991732
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem range69 {n : ℕ} (h : 37 ≤ n) (e : n ≤ 69) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  exact from_checks 37 68 3078
    3833254567597047817158687343791941239642936127392035
    4224728993517511354354059816239082283427447332147923
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem range134 {n : ℕ} (h : 70 ≤ n) (e : n ≤ 134) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  exact from_checks 70 133 7482
    6121102021547690827471383828310734109483866754676168630995530897314879717131661657545180683451191
    9596446973801612853484446935567658202723075510294001871511576079622329461418562375625522306864001
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem range261 {n : ℕ} (h : 135 ≤ n) (e : n ≤ 261) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  exact from_checks 135 260 300402
    58192909017655880501076611213869786782583944968773190635917514043099318076581552074218690743969193658782978481049716267458873775710045068885392289131759107292650023134075765862785660623461
    79267931519229054723261767602814841029257160516943810115805569135531492169505337010954106940885320383413953709441095240441066466927103448271691460143170521650849675797818480256243290004971
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem range515 {n : ℕ} (h : 262 ≤ n) (e : n ≤ 515) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  exact from_checks 262 514 130092
    101569667767181576180874864366645197897641574150272520705389400405934666483708353118061043443907847957446787407600346875701406239995603453631116942212071766779723231405089422791564234954734229183756522600074531121688840687329953814029867220929179193677664557898329232745174347626495494943574319887741430974754459559101959519538215831216308954963831500557169801776316
    16325782597801420101080813934010606383891716657314820397736123298131945100659358457366151288286729639111154023352825111198264526899744312308687496090130135182630022521369336890235913190482779881164180936486210935205707612298156951576366792566506597151706468645212927682535968084560315389064589536723141285041992969226794574572539884415266696618922228236678859355621
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem range1024 {n : ℕ} (h : 516 ≤ n) (e : n ≤ 1024) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  exact from_checks 516 1023 82662
    2253016501346973190471133002804569561616274227247094202912695300001777149689173697528516983238661334096976363307741779800140628123026764676900310706082204855839510021158861613676830980284768516511962017805583795290256334158859571480560526842948155538550111048930129220774844761728123015897151538240424635669867159574145758577534531692913726429647162412524776822354003860691181779779323403686547493760406963057779964140302863314587059493918408873862871917303750287701297051188170057076582348079199127086376960622233332935530210963713350109573416047150306188199896429010536183730203931618526667429473052347783194609562660421729583139994443709558677572046974149102561022218514564230676988961523533990777671809566907087543431
    1196272461830378057210145180576795366274426261331241857828214620218978610134705346704809044151159281128083885529806036834375413184383558719571063538158345489057760493546073499114276556019457494608097136295589077914250043938731924192956699907678303283165610519679510567418292942253085920879794288694217239816683224677471335776219908686149226592136054906368308227689629574374349013562748126631758514302024874426082779352951452986319779483118138955689956882937788297535071060475359180254670950696607728013238053658451903699546058125875443561997321192580325811830807346975499842326368613164764450523573136246784191846741789971721463314854348824343371893756092055099396765372572152731961485399296139528168317777722586518907075
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

theorem through1024 (n : ℕ) (lo : 6 < n) (hi : n ≤ 1024) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  by_cases h11 : n ≤ 11
  · exact range11 (by omega) h11
  by_cases h20 : n ≤ 20
  · exact range20 (by omega) h20
  by_cases h36 : n ≤ 36
  · exact range36 (by omega) h36
  by_cases h69 : n ≤ 69
  · exact range69 (by omega) h69
  by_cases h134 : n ≤ 134
  · exact range134 (by omega) h134
  by_cases h261 : n ≤ 261
  · exact range261 (by omega) h261
  by_cases h515 : n ≤ 515
  · exact range515 (by omega) h515
  exact range1024 (by omega) hi

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 40000 in
theorem last_range {n : ℕ} (lo : 1023 ≤ n) (hi : n ≤ 2036) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  exact from_checks 1023 2035 3416160
    15330284302375490405403346202519713065597823401279209699358451990339379065863745886943767775645292068449699024897577416846563116968739007718592912945921792604531801415283530275943958672457267701583223030947369545486825253972914135870723890992805706765247772986918065555743653500643525184268646065752015749359624860332136390409057080240428081382334563293987326595064007128220225518446035258469062282085785123658222679137140632631157974510451831719539733183186294781641417099717628385584016475874330781355476910148210540419355124806649853279418874064518506620474116921733822124580376387381356693830708266645605387006178495938857656636033089823103810721949166292454418838547666232844286914705944705828691693597635152499390240021366839108225979171327269715443760044422385704536180246450387948677343241378602556274673431646355443726368124687356390343200127559560862342233806815465512065514015197068847837241665045632947284720014068245602614833542026646417718838941496634375323231250754149644182389278357112938598322417574765231274352390463950985598379907763789483415892795849145295240910677935233220035539879844190642662873940276704862625042688204765591620322744915610414113945139545880468612314434475144864837215185648382718001643029057982239742232045519852384725922473842430006395601661224438380695297929803140467293636584307214056924999398710729069865471666659076015862081954252296277277462678616199975903359022628160791951594229985
    16192290213054677102925373407640187688209084187291206257229530492733785433325284821170603201198845376165496029693812488290116977234708331984908489069627544725283372581328876458957713986183934347389902587427057769637471695811547456391337211855918114921334775822112103426743888091477421636346958259187504326220441958848312142392203443749687404440309633846847019857757974355325575991527369623961850628079654492679309804129962623329968171710183041369398541470341566227371902774131327714763196048014584173095248773200807885269128396161626248255507468566519812200855798162003968577803603683484777634680847167106616359413923865438421250662306780230937480368966648172963020686767055605004456823480210800851872694582562397226402326698248855641849524158020934272582779976350171601745868814711734128396374809408919814754338081131043275036641792117310897609366843937915238544946481145728508938982462908737125759545306756647420497350247621102248584315064875216675118665335113359166556270692306521567114701112741825943439193770565184377008558431059034186104165346930956278315362300554407748831067532897158642164567973966641940868829031149542336631886530487855101642011062687238976983300444094121145276204590936438898362820667463752619660898275457567342688390016628106638236275337318508846759119712448385104735570039299178514994272303088812379854688848553520262564495107323930499110890498049889812711578582143098910098621418716215887244826883437
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) lo hi

theorem initial (n : ℕ) (lo : 6 < n) (hi : n ≤ 2036) :
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) := by
  by_cases small : n ≤ 1024
  · exact through1024 n lo small
  exact last_range (by omega) hi

def H1 : Prop :=
  ∀ j : ℕ, let m := 1018 * 2^j; let lo := 2*m+1; let k := 3*m-1;
    ∃ c x y : ℕ, 0 < c ∧ 6 ∣ c ∧ c*5^(k+1) < 5^(lo+lo) ∧
             5 ≤ c*5^(k+1)-1 ∧ c*5^(k+1)+1 < (5^(k+1)-1)^2 ∧
             (let v := (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % (c*5^(k+1)-1); a * ((s + ((c*5^(k+1)-1)-5)) * s + 5) % (c*5^(k+1)-1)) k); (v*v+v) % (c*5^(k+1)-1) = 1) ∧
             (let v := (Nat.rec (motive := fun _ => ℕ) y (fun _ a => let s := a*a % (c*5^(k+1)+1); a * ((s + ((c*5^(k+1)+1)-5)) * s + 5) % (c*5^(k+1)+1)) k); (v*v+v) % (c*5^(k+1)+1) = 1)

def H2 : Prop :=
  ∀ j : ℕ, let m := 1018 * 2^j; let lo := 3*m+1; let k := 4*m-1;
    ∃ c x y : ℕ, 0 < c ∧ 6 ∣ c ∧ c*5^(k+1) < 5^(lo+lo) ∧
             5 ≤ c*5^(k+1)-1 ∧ c*5^(k+1)+1 < (5^(k+1)-1)^2 ∧
             (let v := (Nat.rec (motive := fun _ => ℕ) x (fun _ a => let s := a*a % (c*5^(k+1)-1); a * ((s + ((c*5^(k+1)-1)-5)) * s + 5) % (c*5^(k+1)-1)) k); (v*v+v) % (c*5^(k+1)-1) = 1) ∧
             (let v := (Nat.rec (motive := fun _ => ℕ) y (fun _ a => let s := a*a % (c*5^(k+1)+1); a * ((s + ((c*5^(k+1)+1)-5)) * s + 5) % (c*5^(k+1)+1)) k); (v*v+v) % (c*5^(k+1)+1) = 1)

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → OMA.R_oeis_a212488_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  suffices all : ∀ j : ℕ, n ≤ 2036 * 2^j →
    ∃ k : ℕ, 0 < k ∧ k < 5^n ∧ 6 ∣ 5^n - k ∧
      Nat.Prime ((5^n-k)*5^n-1) ∧ Nat.Prime ((5^n-k)*5^n+1) by
    exact all n (by have := Nat.lt_two_pow_self (n := n); omega)
  intro j
  induction j with
  | zero =>
    intro upper
    exact initial n hn (by simpa using upper)
  | succ j ih =>
    intro upper
    rw [pow_succ] at upper
    by_cases sm : n ≤ 2036 * 2^j
    · exact ih sm
    by_cases mid : n ≤ 3*(1018*2^j)
    · obtain ⟨c,x,y,hc,h6,small,large,size,a,b⟩ := h1 j
      exact from_checks (2*(1018*2^j)+1) (3*(1018*2^j)-1) c x y hc h6 small large size a b
        (by omega) (by omega)
    obtain ⟨c,x,y,hc,h6,small,large,size,a,b⟩ := h2 j
    exact from_checks (3*(1018*2^j)+1) (4*(1018*2^j)-1) c x y hc h6 small large size a b
      (by omega) (by omega)

end OMA.R_oeis_a212488_R1_H2_R1_H2_R1
