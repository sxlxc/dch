module

public import DCH.Machine.RecordCall
import Mathlib.Tactic

/-! Doubly linked ownership of native heap records. Allocation inserts a
new head. Releasing any member changes at most two other rows. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open RecordFields
open scoped Classical

def front (xs : List ℕ) (stop : Word) := (xs.head?.map Word.ptr).getD stop
def back (xs : List ℕ) (start : Word) := (xs.getLast?.map Word.ptr).getD start
@[simp] theorem front_nil (w) : front [] w=w := rfl
@[simp] theorem front_cons (a xs w) : front (a::xs) w=.ptr a := rfl
@[simp] theorem back_nil (w) : back [] w=w := rfl
theorem back_cons (a xs w) : back (a::xs) w=back xs (.ptr a) := by cases xs <;> rfl
theorem front_append (xs ys : List ℕ) (w : Word) : front (xs++ys) w=front xs (front ys w) := by cases xs <;> rfl

def Thread (e : Extra 2) : Word → List ℕ → Word → Prop
  | _,[],_ => True
  | p,a::xs,n => e a 0=p ∧ e a 1=front xs n ∧ Thread e (.ptr a) xs n

theorem Thread.mono {e f : Extra 2} {xs p n} (ok : Thread e p xs n) (same : ∀ a∈xs, f a=e a) : Thread f p xs n := by
  induction xs generalizing p with
  | nil => trivial
  | cons a xs ih =>
    change _ ∧ _ ∧ _
    rw [same a (.head _)]
    exact ⟨ok.1,ok.2.1,ih ok.2.2 (fun i hi => same i (.tail _ hi))⟩

theorem thread_append (e : Extra 2) (p n : Word) (xs ys : List ℕ) :
    Thread e p (xs++ys) n ↔ Thread e p xs (front ys n) ∧ Thread e (back xs p) ys n := by
  induction xs generalizing p with
  | nil => simp [Thread]
  | cons a xs ih =>
    change (e a 0=p ∧ e a 1=front (xs++ys) n ∧ Thread e (.ptr a) (xs++ys) n) ↔ _
    rw [front_append,ih,back_cons]
    change _ ↔ (_ ∧ _ ∧ _) ∧ _
    tauto

def setLink (e : Extra 2) (slot : Word) (f : Fin 2) (w : Word) : Extra 2 :=
  match slot with | .ptr a => Function.update e a (Function.update (e a) f w) | _ => e

theorem setLink_away (e : Extra 2) (slot : Word) (f : Fin 2) (w : Word) {a : ℕ} (ne : Word.ptr a≠slot) :
    setLink e slot f w a=e a := by
  cases slot with
  | ptr b => exact Function.update_of_ne (fun (eq : a=b) => ne (congrArg Word.ptr eq)) ..
  | _ => rfl

theorem front_mem {xs : List ℕ} {a : ℕ} (eq : Word.ptr a=front xs .nil) : a∈xs := by
  cases xs with | nil => cases eq | cons b bs => exact List.mem_cons.mpr (.inl (Word.ptr.inj eq))

theorem back_mem {xs : List ℕ} {a : ℕ} (eq : Word.ptr a=back xs .nil) : a∈xs := by
  unfold back at eq
  cases e : xs.getLast? with
  | none => rw [e] at eq;cases eq
  | some b => rw [e] at eq;exact (Word.ptr.inj eq) ▸ List.mem_of_getLast? e

theorem Thread.frontChange {e xs p n} (ok : Thread e p xs n) (nd : xs.Nodup) (w : Word) :
    Thread (setLink e (front xs .nil) 0 w) w xs n := by
  cases xs with
  | nil => trivial
  | cons a xs =>
    refine ⟨by simp [setLink],by simpa [setLink] using ok.2.1,?_⟩
    exact ok.2.2.mono (fun i hi => setLink_away _ _ _ _ (fun eq => (List.nodup_cons.mp nd).1 ((Word.ptr.inj eq) ▸ hi)))

theorem Thread.backChange {e xs p n} (ok : Thread e p xs n) (nd : xs.Nodup) (w : Word) :
    Thread (setLink e (back xs .nil) 1 w) p xs w := by
  induction xs generalizing p with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil =>
      have addr : back [a] .nil=.ptr a := rfl
      exact ⟨by simpa [addr,setLink] using ok.1,by simp [addr,setLink],trivial⟩
    | cons b bs =>
      have addr : back (a::b::bs) .nil=back (b::bs) .nil := by simp [back,List.getLast?_cons_cons]
      have ne : Word.ptr a≠back (b::bs) .nil := fun h => (List.nodup_cons.mp nd).1 (back_mem h)
      have same := setLink_away e _ 1 w ne
      rw [addr]
      exact ⟨same ▸ ok.1,same ▸ ok.2.1,ih ok.2.2 (List.nodup_cons.mp nd).2⟩

def inserted (e : Extra 2) (xs : List ℕ) (a : ℕ) :=
  setLink (Function.update e a ![.nil,front xs .nil]) (front xs .nil) 0 (.ptr a)

theorem insert_thread {e xs a} (ok : Thread e .nil xs .nil) (nd : xs.Nodup) (fresh : a∉xs) :
    Thread (inserted e xs a) .nil (a::xs) .nil := by
  let base : Extra 2 := Function.update e a ![.nil,front xs .nil]
  have past := ok.mono (f:=base) (fun i hi => Function.update_of_ne (fun (eq : i=a) => fresh (eq ▸ hi)) ..)
  have top : inserted e xs a a=![.nil,front xs .nil] :=
    (setLink_away base _ 0 _ (fun eq => fresh (front_mem eq))).trans (Function.update_self ..)
  exact ⟨top ▸ rfl,top ▸ rfl,past.frontChange nd _⟩

def unlinked (e : Extra 2) (pre post : List ℕ) :=
  setLink (setLink e (back pre .nil) 1 (front post .nil)) (front post .nil) 0 (back pre .nil)

theorem unlink_thread {e pre a post} (ok : Thread e .nil (pre++a::post) .nil) (nd : (pre++a::post).Nodup) :
    Thread (unlinked e pre post) .nil (pre++post) .nil := by
  obtain ⟨left,right⟩ := (thread_append ..).mp ok
  obtain ⟨l,r,apart⟩ := List.nodup_append.mp nd
  have sep (i : ℕ) (hi : i∈pre) (hit : i∈post) : False := apart i hi i (.tail a hit) rfl
  let f := setLink e (back pre .nil) 1 (front post .nil)
  have ln : Thread f .nil pre (front post .nil) := left.backChange l _
  have rn : Thread f (.ptr a) post .nil := right.2.2.mono (fun i hi =>
    setLink_away _ _ _ _ (fun eq => sep i (back_mem eq) hi))
  apply (thread_append ..).mpr
  exact ⟨ln.mono (fun i hi => setLink_away _ _ _ _ (fun eq => sep i hi (front_mem eq))),
    rn.frontChange (List.nodup_cons.mp r).2 _⟩

end DCH.PointerMachine.Arena
