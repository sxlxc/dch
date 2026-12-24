module

public import DCH.Hull.ChartSlotPeelSlots
import Mathlib.Tactic

/-! A promoted extractor and its hidden survivor Family initialize the two persistent managers. -/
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

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

theorem Split.sets (res : Split hs ranks d node leaf frame X Y l s H m mate t J k next bs) :
    leafPoints Y=vertexFinset l.lines ∧ Disjoint (leafPoints Y) (left l.lines) ∧
      leafPoints Y∪left l.lines=l.lines := by
  have eq : leafPoints Y=vertexFinset l.lines := by
    unfold leafPoints
    rw [res.hull.points,JoinDelete.upperChain_vertices];ext;simp
  rw [eq,Finset.union_comm]
  exact ⟨rfl,res.balance.2.2.1.symm,res.balance.2.2.2⟩

def Mirrored (d : JoinDelete.Physical.Directory) (H J : Rows 9) (S : Finset Point)
    (slots : Point → List ℕ) :=
  Site.Based d J S slots ∧ ∀p∈S,∀i∈slots p,i∈H.keys

def built (d : JoinDelete.Physical.Directory) (b : ExtractorMove.Mem)
    (owner node i : ℕ) (Y : List Cell) (R U : Finset Point)
    (slots : Point → List ℕ) (time₁ time₂ : ℕ) :=
  ∃n n' k x y ans out,
    Site.Wired d b owner node i (leafPoints Y) R U time₁ time₂ slots n n' k x y ans out ∧
    ∃l' r' A B, Site.Attached d b.heap (x.movedTo n'.heap) y n' l' r'
      (leafPoints Y∪R) U A B slots k ∧

    Site.Active d b.heap (x.movedTo k.heap) (y.movedTo k.heap) (leafPoints Y∪R∪U)
      (added (added slots A) B) l' r' owner Y R U false false ∧
    Site.setupTime ans out A B+Site.equity (x.movedTo k.heap) (y.movedTo k.heap)≤
      (Site.birthRate Books.rate+96)*(1+time₁+time₂)

def Route (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (owner node i : ℕ)
    (l r : Block rep) (Y B : List Cell) (b : ExtractorMove.Mem) (slots : Point → List ℕ) :=
  Family hs ranks ∅ d b.heap r i B ∧
    ∃Z,∃hidden : Block rep,Family hs ranks ∅ d b.heap hidden node Z ∧
      hidden.lines=left l.lines ∧ hidden.weight=l.weight ∧
      built d b owner node i Y (left l.lines) r.lines slots (Y.length+Z.length) B.length

theorem Split.activate
    (res : Split hs ranks d node leaf frame X Y l s H m mate t J k next bs)
    (third : Family hs ranks ∅ d H r i B) (sep : Disjoint r.lines l.lines)
    (prior : Mirrored d H J (l.lines∪r.lines) slots)
    (eq : a.heap=J) (stage : Bind.Result d a b Y owner node) :
    Route hs ranks d owner node i l r Y B b slots := by
  subst J
  obtain ⟨Z,hidden,tree,lines,weight⟩ := res.lower
  have fresh := stage.changed.tree tree
  have other := stage.changed.tree (res.other third sep)
  obtain ⟨_,low,union_⟩ := res.sets
  have high : Disjoint (leafPoints Y∪left l.lines) r.lines := union_.symm ▸ sep.symm

  have based : Site.Based d b.heap (leafPoints Y∪left l.lines∪r.lines) slots := by
    rw [union_]
    intro q hq
    obtain ⟨base,stack⟩ := prior.1 q hq
    exact ⟨stage.changed.point _ base,stage.history _ _ stack⟩
  have clear : Site.Clear (leafPoints Y∪left l.lines∪r.lines) slots owner Y := by
    rw [union_]
    intro q hq j hj mem
    rcases List.mem_cons.mp mem with rfl|hit
    · exact stage.fresh (JoinFork.stack_live (prior.1 _ hq).2 _ (.tail _ hj))
    exact res.fresh _ hit (prior.2 _ hq _ hj)
  have rhs : JoinVisibility.HullList d b.heap (left l.lines) Z := lines ▸ fresh.current.hull
  obtain ⟨n,n',k',x,y,ans,out,setup⟩ := Site.wireLeaf b stage.placed
    fresh.current.thread other.current.thread rhs other.current.hull stage.leftReg stage.rightReg
    low high (slots:=slots) (fun q hq => (based q hq).2)
  exact ⟨other,_,_,fresh,lines,weight,n,n',k',x,y,ans,out,setup,
    setup.activate stage.placed stage.owns based clear⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
