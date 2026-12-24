module

public import DCH.JoinDelete.ExtractorRouteReturnBits
import Mathlib.Tactic

/-! Separate the visibility field from the deletion field, and justify marking a point by its stable base. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Paper.Refresh
open LocatorStack (Stack BatchFrame)
variable {F R U : Finset Point} {slots : Point → List ℕ} {l₀ j : ℕ} {sd : Bool}
  {src dst : Entry} {live : Point → Bool} {c : Cell}

local notation "path_" => Active D h x y F slots l r l₀ xs R U sd d
local notation "pool_" => (leafPoints xs∪R∪U)
local notation "rd" => FingerTree.Code.read

variable {V W : Point → Prop} {H : Storage}

/-- The point bases carry the two bits from Section 3.2, even for hidden deletions. -/
def Signals (D : Physical.Directory) (H : Storage) (F : Finset Point)
    (live : Point → Bool) (visible : Point → Prop) :=
  ∀q∈F,rd H (D.base q) 3=some (flag (D.base q) (!live q)) ∧
    rd H (D.base q) 4=some (flag (D.base q) (decide (visible q)))

theorem Signals.same (old : Signals D H F live V)
    (fields : ∀p∈F,∀f : Fin 9,f=3 ∨ f=4 → rd k (D.base p) f=rd H (D.base p) f) :
    Signals D k F live V := fun p hp =>
  ⟨(fields p hp _ (.inl rfl)).trans (old p hp).1,(fields p hp _ (.inr rfl)).trans (old p hp).2⟩

theorem Signals.change (old : Signals D H F live V) (eq : ∀q∈F,V q ↔ W q) :
    Signals D H F live W := by
  intro q hq
  rw [←propext (eq _ hq)]
  exact old _ hq

theorem Index.base_eq (ix : Index D x y slots F) {q : Point} (hp : p∈F) (hq : q∈F)
    (eq : D.base p=D.base q) : p=q := by
  obtain ⟨u,a,ax,ay⟩ := (ix _ hp).base
  obtain ⟨v,b,bx,by_⟩ := (ix _ hq).base
  change x.heap.lookup (D.base p)=some u at a
  rw [eq,b] at a
  cases Option.some.inj a
  exact Prod.ext (Word.scalar.inj (ax.symm.trans bx)) (Word.scalar.inj (ay.symm.trans by_))

open RootDelete (marked)

theorem Index.mark_bits (ix : Index D x y slots F) (homes : Homes D h F) (hp : p∈F) :
    Bits h x.heap (marked x.heap (D.base p)) := by
  have used := ((ix _ hp).free _ List.mem_cons_self).1
  have same (i) (ne : i≠D.base p) :
      (marked x.heap (D.base p)).lookup i=x.heap.lookup i := by
    obtain ⟨row,lk,_,_⟩ := (ix _ hp).base
    change x.heap.lookup (D.base p)=some row at lk
    simp [marked,setField,lk,Finmap.lookup_insert_of_ne,ne]
  refine ⟨fun _ hi => same _ (fun eq => hi (eq.symm ▸ homes p hp)),?_,?_⟩
  · intro i j ptr
    apply same
    rintro rfl
    obtain ⟨row,lk,u,_⟩ := (ix _ hp).base
    have col : rd x.heap (D.base p) 0=some (.scalar p.1) := Option.map_eq_some_iff.mpr ⟨_,lk,u⟩
    cases Option.some.inj (col.symm.trans ptr)
  intro i f a b
  have avail : D.base p∈(setField x.heap (D.base p) 3 (.ptr (D.base p))).keys := by
    rw [set_keys];exact used
  simp [marked,set_read avail,set_read used,a,b]

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
