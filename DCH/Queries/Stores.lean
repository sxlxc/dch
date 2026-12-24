module

public import DCH.Queries.Public
public import DCH.IntervalTree.SecondaryStore
import Mathlib.Tactic

/-! Eight maintained copies of a dynamic parametric heap suffice for
the four primal coordinate frames and their slope-reflected searches. Each
copy has its own enumerable registry and historical-size rebuild. -/

@[expose] public section
noncomputable section
namespace DCH.Primal
open IntervalTree SecondaryStore Parametric Rebuild Cslib.Algorithms.Lean

abbrev Eight (H : Type) := Frame → Bool → H

def total (f : Eight ℕ) : ℕ :=
  (Frame.all.map (fun k => f k false + f k true)).sum

theorem total_le {f g : Eight ℕ} (h : ∀ k b, f k b ≤ g k b) : total f ≤ total g :=
  List.sum_le_sum (fun k _ => Nat.add_le_add (h k false) (h k true))

theorem total_add (f g : Eight ℕ) : total (fun k r => f k r + g k r) = total f + total g := by
  simp [total,Frame.all]
  omega

@[simp] theorem total_const (n : ℕ) : total (fun _ _ => n) = 8*n := by simp [total,Frame.all]; omega

/-- Evaluate all eight calls, retaining their results in fixed slots. -/
def tabulate {H : Type} (f : Eight (TimeM ℕ H)) : TimeM ℕ (Eight H) := do
  let e ← f .east false
  let er ← f .east true
  let n ← f .north false
  let nr ← f .north true
  let w ← f .west false
  let wr ← f .west true
  let s ← f .south false
  let sr ← f .south true
  return fun k rev => match k,rev with
    | .east,false => e | .east,true => er
    | .north,false => n | .north,true => nr
    | .west,false => w | .west,true => wr
    | .south,false => s | .south,true => sr

@[simp] theorem tabulate_slot {H} (f : Eight (TimeM ℕ H)) (k r) :
    (tabulate f).ret k r = (f k r).ret := by cases k <;> cases r <;> rfl

theorem tabulate_time {H} (f : Eight (TimeM ℕ H)) :
    (tabulate f).time = total (fun k r => (f k r).time) := by simp [tabulate,total,Frame.all]; omega

def transform (k : Frame) (r : Bool) (p : Point) : Point :=
  if r then reflectSlope (k.apply p) else k.apply p

theorem transform_inj (k : Frame) (r : Bool) : Function.Injective (transform k r) := by
  cases r with
  | false => exact k.inj
  | true => exact (Function.LeftInverse.injective reflectSlope_twice).comp k.inj

theorem chartSet_eq (S : Finset Point) (k r) : chartSet S k r = S.image (transform k r) := by
  cases r <;> simp [chartSet,Finset.image_image,Function.comp_def] <;> rfl

@[simp] theorem chartCard (S : Finset Point) (k r) : (chartSet S k r).card = S.card := by
  rw [chartSet_eq,Finset.card_image_of_injective _ (transform_inj ..)]

@[simp] theorem mem_chartSet {S : Finset Point} (k r) (p : Point) :
    transform k r p ∈ chartSet S k r ↔ p ∈ S := by
  rw [chartSet_eq,Finset.mem_image]
  exact ⟨fun ⟨a,ha,he⟩ => transform_inj k r he ▸ ha,fun hp => ⟨p,hp,rfl⟩⟩

theorem chartInsert (k : Frame) (b : Bool) (S : Finset Point) (p : Point) :
    chartSet (Insert.insert p S) k b = Insert.insert (transform k b p) (chartSet S k b) := by
  simp [chartSet_eq]

theorem chartErase (k : Frame) (b : Bool) (S : Finset Point) (p : Point) :
    chartSet (S.erase p) k b = (chartSet S k b).erase (transform k b p) := by
  simp [chartSet_eq,Finset.image_erase (transform_inj k b)]

abbrev Stores (H : Type) := Eight (State H)

namespace Stores
variable {H : Type} {D : ℕ → ℕ}

def Valid (hp : Heap H D) (s : Stores H) (S : Finset Point) : Prop :=
  ∀ k r, (s k r).Valid hp.toVerticalHeap ∧ Columns.Dictionary.contents (s k r).members = chartSet S k r

def size (s : Stores H) := (s .east false).epoch.live

theorem live {hp : Heap H D} {s S} (v : Valid hp s S) (k r) : (s k r).epoch.live = S.card :=
  (v k r).1.2.1.symm.trans ((congrArg Finset.card (v k r).2).trans (chartCard ..))

def empty (hp : Heap H D) : Stores H := fun _ _ => SecondaryStore.empty hp.toVerticalHeap

theorem empty_valid (hp : Heap H D) : Valid hp (empty hp) ∅ :=
  fun k r => ⟨empty_ok _,by simp [empty,SecondaryStore.empty,Columns.Dictionary.contents,chartSet_eq]⟩

def credit (hp : Heap H D) (s : Stores H) := total fun k r => SecondaryStore.credit hp.toVerticalHeap (s k r)

theorem empty_credit (hp : Heap H D) : credit hp (empty hp) = 0 := by
  simp [credit,total,Frame.all,empty,SecondaryStore.credit,SecondaryStore.empty,
    Epoch.potential,hp.empty_credit]

def space (hp : Heap H D) (s : Stores H) := total (fun k r => hp.space (s k r).heap+(s k r).members.size+2)+8

theorem space_bound (hp : Heap H D) {s S} (v : Valid hp s S) :
    space hp s ≤ (16*hp.factor+32)*(S.card+1) := by
  have le := total_le (fun k r => (SecondaryStore.space_bound hp.toVerticalHeap (v k r).1).trans_eq
    (congrArg (fun n => (2*hp.factor+3)*(n+1)) (live v k r)))
  rw [total_const] at le
  unfold space
  nlinarith

def addPoint (hp : Heap H D) (s : Stores H) (p : Point) : TimeM ℕ (Stores H) :=
  tabulate fun k r => SecondaryStore.insert hp.toVerticalHeap (s k r) (transform k r p)

def erasePoint (hp : Heap H D) (s : Stores H) (p : Point) : TimeM ℕ (Stores H) :=
  tabulate fun k r => SecondaryStore.erase hp.toVerticalHeap (s k r) (transform k r p)

private theorem total_credit {hp : Heap H D} (s : Stores H) (f : Eight (TimeM ℕ (State H))) (b : ℕ)
    (rate : ∀ k r, (f k r).time + SecondaryStore.credit hp.toVerticalHeap (f k r).ret ≤ SecondaryStore.credit hp.toVerticalHeap (s k r) + b) :
    (tabulate f).time+credit hp (tabulate f).ret ≤ credit hp s+8*b := by
  have le := total_le rate
  rw [total_add,total_add,total_const] at le
  simpa only [tabulate_time,credit,tabulate_slot] using le

theorem add_ok (hp : Heap H D) {s S} (v : Valid hp s S) {p} (fresh : p ∉ S) :
    let st := addPoint hp s p
    Valid hp st.ret (Insert.insert p S) ∧
      st.time+credit hp st.ret ≤ credit hp s+8*(6*hp.factor+25)*logBudget (S.card+1) := by
  have one (k r) := SecondaryStore.insert_ok hp.toVerticalHeap (v k r).1 (transform k r p)
    (by rw [(v k r).2,mem_chartSet]; exact fresh)
  constructor
  · intro k r
    simp only [addPoint,tabulate_slot,chartInsert]
    exact ⟨(one k r).1,(one k r).2.1.trans (congrArg _ (v k r).2)⟩
  · rw [Nat.mul_assoc]
    apply total_credit
    intro k r
    simpa only [live v] using (one k r).2.2

theorem erase_ok (hp : Heap H D) (mono : Monotone D) {s S} (v : Valid hp s S) {p} (present : p ∈ S) :
    let st := erasePoint hp s p
    Valid hp st.ret (S.erase p) ∧ st.time+credit hp st.ret ≤ credit hp s +
      8*((6*hp.factor+32)*logBudget S.card+hp.factor*(D (2*S.card)+1)) := by
  have one (k r) := SecondaryStore.erase_ok hp.toVerticalHeap (v k r).1 (transform k r p)
    (by rw [(v k r).2,mem_chartSet]; exact present)
  constructor
  · intro k r
    simp only [erasePoint,tabulate_slot,chartErase]
    exact ⟨(one k r).1,(one k r).2.1.trans (congrArg (fun B : Finset Point => B.erase (transform k r p)) (v k r).2)⟩
  · apply total_credit
    intro k r
    have dens := (s k r).epoch.density
    rw [live v k r] at dens
    have price := (one k r).2.2
    rw [live v k r] at price
    have cap := Nat.mul_le_mul_left hp.factor (Nat.add_le_add_right (mono dens) 1)
    omega

def queries (hp : Heap H D) (s : Stores H) : Oracles where
  vertical k b t := hp.vertical (s k b).heap t
  contact k b q := hp.contact (s k b).heap q

/-- The additional tie-breaking property is realized by the concrete base
heap and preserved by the directional variant of the interval-tree query. -/
def Directional (hp : Heap H D) := ∀ {s B n}, hp.rep s B n →
  ∀ t, DirectionalAnswer B t (hp.vertical s t).ret

theorem queries_valid {hp : Heap H D} (dir : Directional hp) {s S} (v : Valid hp s S) :
    (queries hp s).Valid S := by
  constructor
  · intro k r t
    exact (v k r).2 ▸ dir (v k r).1.2.2 t
  · intro k r q
    exact (v k r).2 ▸ (hp.contact_ok (v k r).1.2.2 q).1

theorem queries_bound {hp : Heap H D} {s S} (v : Valid hp s S) :
    (queries hp s).Budget (hp.factor*(logBudget S.card+1)) := by
  have bound (k r) : logBudget (s k r).epoch.history ≤ logBudget S.card+1 := by
    apply logBudget_twice
    have := (s k r).epoch.density
    rw [live v k r] at this
    omega
  exact ⟨fun k r t => (hp.vertical_ok (v k r).1.2.2 t).2.trans (Nat.mul_le_mul_left _ (bound k r)),
    fun k r q => (hp.contact_ok (v k r).1.2.2 q).2.trans (Nat.mul_le_mul_left _ (bound k r))⟩

end Stores
end DCH.Primal
