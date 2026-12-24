module

public import DCH.Hull.ChartSlotCompanionFlatComplete
public import DCH.Hull.ChartSlotGroveDeferredHistory
import Mathlib.Tactic

/-! Protected copy of the original exposed vertices for the recursive extraction pass. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

structure Row (H : Rows 9) (x y : Cell) : Prop where
  point : y.point=x.point
  base : y.base=x.base
  guard_ : FingerTree.Code.read H y.addr 2=some (.scalar 0)
  ref : FingerTree.Code.read H y.addr 3=some (.ptr x.addr)

inductive Copy (H : Rows 9) : List Cell → List Cell → Prop
  | nil : Copy H [] []
  | cons {x y : Cell} {X Y : List Cell} (one : Row H x y)
      (edge : FingerTree.Code.read H y.addr 0=some (.ptr y.base))
      (tail_ : FingerTree.Code.read H y.addr 1=some (head Y))
      (base : Base H y)
      (rest : Copy H X Y) : Copy H (x::X) (y::Y)

theorem Copy.chain (copy : Copy H X Y) : Merger.Physical.Chain H 1 Y := by
  induction copy with
  | nil => trivial
  | cons _ edge tail_ base _ ih =>
    obtain ⟨r,rd,eq⟩ := Option.map_eq_some_iff.mp edge
    exact ⟨r,rd,eq,by simpa [FingerTree.Code.read,rd] using tail_,base,ih⟩

theorem Copy.points (copy : Copy H X Y) : Y.map Cell.point=X.map Cell.point := by
  induction copy with
  | nil => rfl
  | cons one _ _ _ _ ih => simp only [List.map_cons,one.point,ih]

theorem Copy.bases (copy : Copy H X Y) (bases : ∀x∈X,x.base=d.base x.point) :
    ∀y∈Y,y.base=d.base y.point := by
  induction copy with
  | nil => simp
  | cons one _ _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · rw [one.base,one.point];exact bases _ List.mem_cons_self
    exact ih (fun x hx => bases x (.tail _ hx)) z h

theorem Copy.more (copy : Copy H X Y) (sub : Extends H J) : Copy J X Y := by
  induction copy with
  | nil => exact .nil
  | cons row edge tail_ base _ ih =>
    obtain ⟨r,rd,u,v⟩ := base
    exact .cons ⟨row.point,row.base,Extends.read sub row.guard_,Extends.read sub row.ref⟩
      (Extends.read sub edge) (Extends.read sub tail_) ⟨_,sub _ _ rd,u,v⟩ ih

def Dormant (H : Rows 9) (i : ℕ) :=
  FingerTree.Code.read H i 2=some (.scalar 0)

theorem Dormant.passive (off : Dormant H i) (q : Point) : ¬Prepare.ActiveRow H i q := by
  rintro (⟨_,h⟩|⟨_,(⟨a,_⟩|⟨_,a,_⟩)⟩)
  · exact h off
  · cases Option.some.inj (a.symm.trans off)
  cases Option.some.inj (a.symm.trans off)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
