module

public import DCH.Hull.ChartEdits
public import DCH.Machine.RegisterMap
public import DCH.Machine.HeapFrame
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Eight independent register banks share the same public ports and heap.
A chart owns a finite submap of records. Removing it from the partition
gives exactly the caller frame for a chart operation. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartArena
open PointerMachine ChartEdits HeapFrame

def number : Key → Fin 8
  | (.east,false) => 0 | (.east,true) => 1
  | (.north,false) => 2 | (.north,true) => 3
  | (.west,false) => 4 | (.west,true) => 5
  | (.south,false) => 6 | (.south,true) => 7

theorem number_inj : Function.Injective number := by
  rintro ⟨k,r⟩ ⟨j,b⟩ h
  cases k <;> cases j <;> cases r <;> cases b <;> first | rfl | contradiction

def privateReg (k : Key) (i : Fin K) : Fin (8*K) := finProdFinEquiv (number k,i)

/-- Public ports are shared, and every private register belongs to one chart. -/
def layout (k : Key) : Fin (9+K) ↪ Fin (9+8*K) where
  toFun := Fin.addCases (motive:=fun _ => Fin (9+8*K)) port (fun i => Fin.natAdd 9 (privateReg k i))
  inj' := by
    intro a b
    refine Fin.addCases (fun x => ?_) (fun x => ?_) a <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) b <;> simp only [Fin.addCases_left,Fin.addCases_right]
    · exact fun h => congrArg _ (Fin.castAdd_inj.mp h)
    · intro h; have := congrArg Fin.val h; simp [port] at this; omega
    · intro h; have := congrArg Fin.val h; simp [port] at this; omega
    · intro h
      have eq : (number k,x)=(number k,y) := finProdFinEquiv.injective (show privateReg k x=privateReg k y from (Fin.natAdd_inj 9).mp h)
      exact congrArg _ (congrArg Prod.snd eq)

@[simp] theorem public_port (k : Key) (i : Fin 9) :
    layout (K:=K) k (port i)=port i := by simp [layout,port]
@[simp] theorem private_port (k : Key) (i : Fin K) :
    layout k (Fin.natAdd 9 i)=Fin.natAdd 9 (privateReg k i) := by simp [layout]

theorem separate {k j : Key} (diff : k ≠ j) (i : Fin K) (a : Fin (9+K)) :
    layout k a ≠ Fin.natAdd 9 (privateReg j i) := by
  refine Fin.addCases (fun x => ?_) (fun x => ?_) a
  · intro h
    change layout k (port x)=_ at h
    rw [public_port] at h
    have := congrArg Fin.val h; simp [port] at this; omega
  · intro h
    rw [private_port] at h
    have eq : (number k,x)=(number j,i) := finProdFinEquiv.injective (show privateReg k x=privateReg j i from (Fin.natAdd_inj 9).mp h)
    exact diff (number_inj (congrArg Prod.fst eq))

abbrev Pieces (F : ℕ) := Key → Rows F

def joinRows (H : Pieces F) : List Key → Rows F
  | [] => ∅
  | k::ks => H k ∪ joinRows H ks

def Independent (H : Pieces F) := Pairwise (fun k j => (H k).Disjoint (H j))

def others (H : Pieces F) (k : Key) := joinRows H (order.filter (· != k))

private theorem mem_join {H : Pieces F} {a : ℕ} (ks : List Key) :
    a ∈ joinRows H ks ↔ ∃ k ∈ ks, a ∈ H k := by
  induction ks with
  | nil => simpa [joinRows] using (Finmap.notMem_empty (a:=a) (β:=fun _ : ℕ => Fin F → Word))
  | cons i ks ih => simp [joinRows,ih]

private theorem lookup_join {H : Pieces F} (indep : Independent H) {k : Key} {a : ℕ}
    (mem : a ∈ H k) {ks : List Key} (inc : k ∈ ks) :
    (joinRows H ks).lookup a = (H k).lookup a := by
  induction ks with
  | nil => simp at inc
  | cons j ks ih =>
    by_cases eq : j=k
    · subst j; exact Finmap.lookup_union_left mem
    · have absent : a ∉ H j := indep (Ne.symm eq) a mem
      exact (Finmap.lookup_union_right absent).trans (ih ((List.mem_cons.mp inc).resolve_left (Ne.symm eq)))

private theorem all_mem (k : Key) : k ∈ order := by
  obtain ⟨k,r⟩ := k; cases k <;> cases r <;> decide

theorem disjoint_others {H : Pieces F} (indep : Independent H) (k : Key) :
    (H k).Disjoint (others H k) := by
  intro a ha hb
  obtain ⟨j,hj,h⟩ := (mem_join _).mp hb
  exact indep (by simpa using (List.mem_filter.mp hj).2 : j ≠ k) a h ha

theorem split {H : Pieces F} (indep : Independent H) (k : Key) :
    joinRows H order = H k ∪ others H k := by
  apply Finmap.ext_lookup
  intro a
  by_cases mem : a ∈ H k
  · rw [Finmap.lookup_union_left mem]; exact lookup_join indep mem (all_mem k)
  rw [Finmap.lookup_union_right mem]
  by_cases live : a ∈ joinRows H order
  · obtain ⟨j,hj,ha⟩ := (mem_join _).mp live
    have diff : j ≠ k := fun eq => mem (eq ▸ ha)
    exact (lookup_join indep ha hj).trans (lookup_join indep ha
      (List.mem_filter.mpr ⟨hj,by simpa using diff⟩)).symm
  · rw [Finmap.lookup_eq_none.mpr live,Finmap.lookup_eq_none.mpr]
    intro h
    obtain ⟨j,hj,hm⟩ := (mem_join _).mp h
    exact live ((mem_join _).mpr ⟨j,(List.mem_filter.mp hj).1,hm⟩)

theorem replace {H : Pieces F} (indep : Independent H) (k : Key) (h : Rows F)
    (fresh : h.Disjoint (others H k)) :
    Independent (Function.update H k h) ∧
      joinRows (Function.update H k h) order = h ∪ others H k := by
  have dis {j} (diff : j ≠ k) : h.Disjoint (H j) := fun a ha hj =>
    fresh a ha ((mem_join _).mpr ⟨j,List.mem_filter.mpr ⟨all_mem _,by simpa using diff⟩,hj⟩)
  have sep : Independent (Function.update H k h) := by
    intro i j ne
    by_cases hi : i=k
    · subst i; simpa [Function.update_of_ne ne.symm] using dis ne.symm
    by_cases hj : j=k
    · subst j; simpa [Function.update_of_ne hi] using Finmap.Disjoint.symm _ _ (dis hi)
    · simpa [Function.update_of_ne hi,Function.update_of_ne hj] using indep ne
  refine ⟨sep,?_⟩
  rw [split sep k,Function.update_self]
  congr 1
  have same (ks : List Key) (hk : k ∉ ks) : joinRows (Function.update H k h) ks = joinRows H ks := by
    induction ks with
    | nil => rfl
    | cons j js ih =>
      simp only [List.mem_cons,not_or] at hk
      simp [joinRows,Function.update_of_ne (Ne.symm hk.1),ih hk.2]
  exact same _ (by simp)

theorem join_bound (H : Pieces F) (n : ℕ) (cap : ∀ j, (H j).keys.card ≤ n) (ks : List Key) :
    (joinRows H ks).keys.card ≤ ks.length*n := by
  induction ks with
  | nil => simp [joinRows]
  | cons k ks ih =>
    rw [joinRows,Finmap.keys_union,List.length_cons,Nat.succ_mul]
    have := Finset.card_union_le (H k).keys (joinRows H ks).keys
    have := cap k
    omega

end DCH.Primal.Physical.ChartArena
