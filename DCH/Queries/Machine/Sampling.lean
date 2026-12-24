module

public import DCH.Queries.Machine.Decision
public import DCH.Queries.Samples
import Mathlib.Tactic

/-! Actual chart calls for the eight bounded candidate searches. Distinct
register pairs keep the query point, four cardinal probes, and the
source and both endpoints in each chart. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace.Sampling
open PointerMachine IntervalTree Envelope

local instance : Fintype Frame := ⟨Frame.all.toFinset,by simp⟩

abbrev Key := Frame × Bool
abbrev Name := Unit ⊕ Frame ⊕ (Key × Fin 3)

def count := Fintype.card Name
abbrev Env := Plan.Env count

def index (n : Name) : Fin count := Fintype.equivFin Name n
theorem index_inj {a b : Name} : index a=index b ↔ a=b := (Fintype.equivFin Name).injective.eq_iff

def original : Name := .inl ()
def probe (k : Frame) : Name := .inr (.inl k)
def entry (k : Key) (i : Fin 3) : Name := .inr (.inr (k,i))

def point (n : Name) : PointExpr (count+count) := (.var (slotX (index n)),.var (slotY (index n)))
def get (v : Env) (n : Name) : Point := (v (slotX (index n)),v (slotY (index n)))
@[simp] theorem point_value (v : Env) (n : Name) : pointValue v (point n)=get v n := rfl

private theorem x_ne_y (i j : Fin count) : slotX i ≠ slotY j := by
  intro e
  have eq := congrArg Fin.val e
  simp [slotX,slotY] at eq
  omega

@[simp] theorem get_self (v : Env) (n : Name) (p : Point) : get (setPair v (index n) p) n=p := by
  simp [get,setPair,Function.update_of_ne (x_ne_y _ _)]

theorem get_other (v : Env) {n m : Name} (ne : n≠m) (p : Point) : get (setPair v (index m) p) n=get v n := by
  have h : index n≠index m := fun e => ne (index_inj.mp e)
  have x : slotX (index n) ≠ slotX (index m) := fun e => h (Fin.castAdd_inj.mp e)
  have y : slotY (index n) ≠ slotY (index m) := fun e => h (Fin.natAdd_injective _ _ e)
  simp [get,setPair,Function.update_of_ne x,Function.update_of_ne y,Function.update_of_ne (x_ne_y _ _),
    Function.update_of_ne (x_ne_y _ _).symm]

def read (v : Env) (k : Key) : Samples.Row := ⟨get v (entry k 0),get v (entry k 1),get v (entry k 2)⟩

def input (k : Key) := if k.2 then reflectPoint (rotatePoint k.1 (point original)) else rotatePoint k.1 (point original)
def num (k : Key) :=
  let dy := minus (input k).2 (point (entry k 0)).2
  if k.2 then negate dy else dy
def den (k : Key) := minus (input k).1 (point (entry k 0)).1

@[simp] theorem input_value (k : Key) (v : Env) :
    pointValue v (input k)=Samples.query (get v original) k.1 k.2 := by
  cases k with | mk k r => cases r <;> simp [input,Samples.query]

theorem slope_value (k : Key) (v : Env) : (num k).eval v/(den k).eval v=
    Samples.slope (get v original) k.1 k.2 (get v (entry k 0)) := by
  have hx := congrArg Prod.fst (input_value k v)
  have hy := congrArg Prod.snd (input_value k v)
  change (input k).1.eval v=_ at hx
  change (input k).2.eval v=_ at hy
  cases h : k.2 <;> simp [num,den,h,hx,hy,Samples.slope,edgeSlope,point,get,Expr.eval]
  ring

def directions (k : Key) (next : Plan count) : Plan count :=
  .query .vertical k.1 false (num k) (den k) (index (entry k 1)) (.finish .empty)
    (.query .vertical k.1 true (negate (num k)) (den k) (index (entry k 2)) (.finish .empty) next)

def sample (k : Key) (next : Plan count) : Plan count :=
  .query .contact k.1 k.2 (input k).1 (input k).2 (index (entry k 0)) (directions k next) (directions k next)

private theorem chart_nonempty {S : Finset Point} (h : S.Nonempty) (k : Frame) (r : Bool) :
    (chartSet S k r).Nonempty := by cases r <;> simp [chartSet,h]

abbrev Holds (v : Env) (k : Key) (S : Finset Point) := (read v k).Valid (get v original) k.1 k.2 S

def Preserves (k : Key) (v w : Env) := ∀ n, (∀ i, n≠entry k i) → get w n=get v n

@[simp] theorem original_ne (k : Key) (i : Fin 3) : original ≠ entry k i := by simp [original,entry]

private theorem for_directions {S : Finset Point} (hn : S.Nonempty) (k : Key) (next : Plan count) (v : Env) {ans}
    (src : ∃ a : Option Point, (∀ p, a=some p → p=get v (entry k 0)) ∧
      ((activity (chartSet S k.1 k.2) (Samples.query (get v original) k.1 k.2)).Nonempty →
        BoundAnswer (chartSet S k.1 k.2) (Samples.query (get v original) k.1 k.2) a))
    (run : Plan.Evaluation S (directions k next) v ans) :
    ∃ w, Plan.Evaluation S next w ans ∧ Holds w k S ∧ Preserves k v w := by
  cases run with
  | miss empty _ => exact ((chart_nonempty hn _ _).ne_empty empty).elim
  | hit low more =>
    rename_i p
    let m := setPair v (index (entry k 1)) p
    have keep (n : Name) (h : n≠entry k 1) : get m n=get v n := get_other v h p
    have orig : get m original=get v original := keep _ (original_ne _ _)
    have source : get m (entry k 0)=get v (entry k 0) := keep _ (by simp [entry])
    simp only [Search.valid] at low
    rw [slope_value] at low
    cases more with
    | miss empty _ => exact ((chart_nonempty hn _ _).ne_empty empty).elim
    | hit high final =>
      rename_i z
      let w := setPair m (index (entry k 2)) z
      have keepw (n : Name) (h : n≠entry k 2) : get w n=get m n := get_other m h z
      have qeq := (keepw _ (original_ne _ _)).trans orig
      have seq := (keepw (entry k 0) (by simp [entry])).trans source
      have leq : get w (entry k 1)=p := (keepw _ (by simp [entry])).trans (get_self ..)
      have heq : get w (entry k 2)=z := get_self ..
      change Search.valid _ _ _ ((negate (num k)).eval m) ((den k).eval m) _ .vertical at high
      simp only [Search.valid] at high
      rw [negate_value,neg_div,slope_value,orig,source] at high
      refine ⟨w,final,?_,fun n h => (keepw n (h 2)).trans (keep n (h 1))⟩
      unfold Holds read
      rw [qeq,seq,leq,heq]
      exact ⟨src,low,high⟩

theorem sample_result {S : Finset Point} (hn : S.Nonempty) (k : Key) (next : Plan count) (v : Env) {ans}
    (run : Plan.Evaluation S (sample k next) v ans) :
    ∃ w, Plan.Evaluation S next w ans ∧ Holds w k S ∧ Preserves k v w := by
  cases run with
  | miss answer more =>
    refine for_directions hn k next v ⟨none,by simp,?_⟩ more
    simpa only [Search.valid,←input_value,pointValue] using answer
  | hit answer more =>
    rename_i p
    let m := setPair v (index (entry k 0)) p
    have orig : get m original=get v original := get_other v (original_ne _ _) p
    have src : get m (entry k 0)=p := get_self ..
    obtain ⟨w,final,h,keep⟩ := for_directions hn k next m ⟨some p,by simp [src],by
      rw [orig]; simpa only [Search.valid,←input_value,pointValue] using answer⟩ more
    exact ⟨w,final,h,fun n ne => (keep n ne).trans (get_other v (ne 0) p)⟩

def rows (keys : List Key) (next : Plan count) := keys.foldr sample next

theorem rows_result {S : Finset Point} (hn : S.Nonempty) (keys : List Key) (next : Plan count) (v : Env) {ans}
    (run : Plan.Evaluation S (rows keys next) v ans) :
    ∃ w, Plan.Evaluation S next w ans ∧ (∀ k ∈ keys, Holds w k S) ∧
      ∀ n, (∀ k ∈ keys, ∀ i, n≠entry k i) → get w n=get v n := by
  induction keys generalizing v with
  | nil => exact ⟨v,run,by simp,fun _ _ => rfl⟩
  | cons k keys ih =>
    obtain ⟨m,go,valid,untouched⟩ := sample_result hn k _ v run
    obtain ⟨w,done,all,held⟩ := ih m go
    refine ⟨w,done,?_,fun n ne => (held n (fun j hj => ne j (by simp [hj]))).trans
      (untouched n (ne k (by simp)))⟩
    intro j hj
    by_cases h : j∈keys
    · exact all _ h
    · obtain rfl : j=k := (List.mem_cons.mp hj).resolve_right h
      have qeq := held original (fun _ _ _ => original_ne _ _)
      have same (i : Fin 3) : get w (entry j i)=get m (entry j i) :=
        held _ (fun l hl a eq => h ((show j=l by simpa [entry] using (congrArg (fun n : Name =>
          match n with | .inr (.inr (x,_)) => x | _ => j) eq)) ▸ hl))
      unfold Holds read at valid ⊢
      simpa only [qeq,same] using valid

end DCH.Primal.Physical.Workspace.Sampling
