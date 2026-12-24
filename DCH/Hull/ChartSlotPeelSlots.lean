module

public import DCH.Hull.ChartSlotPeelBindDone
public import DCH.JoinDelete.ExtractorRouteActivate
import Mathlib.Tactic

/-! Stable point bases and initial locator stacks through recursive erasures. -/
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

theorem old_point (tree : Family hs ranks ∅ d H l node X) (hp : p∈l.lines) :
    Base H ⟨0,d.base p,p⟩ := by
  induction tree with
  | @tip h l i A live mem _ =>
    obtain ⟨q,e⟩ := Finset.card_eq_one.mp (Nat.le_antisymm mem.small
      (Finset.card_pos.mpr ⟨p,hp⟩))
    have single : p∈UpperChain l.lines := by
      rw [e] at hp
      rw [e,BlockState.singleton_chain];simpa using hp
    rw [←live.hull.points] at single
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp single
    rw [←live.hull.handles x hx]
    exact (Chain.hasPayload live.thread.cells hx).2
  | branch points _ _ fork _ _ _ _ _ ih₁ ih₂ =>
    rw [points] at hp
    obtain ⟨v,rd,h,k⟩ := (Finset.mem_union.mp hp).elim ih₁ ih₂
    exact ⟨_,fork.extends_ _ _ rd,h,k⟩

theorem base_quiet (base : Base H y) : ∀q∈S,¬ActiveRow H y.base q := by
  obtain ⟨v,rd,a,b⟩ := base
  intro q _
  rintro (⟨(⟨_,ptr,_⟩|⟨_,_,ptr,_⟩),_⟩|⟨ptr,_⟩) <;>
    simp [Wire.word,FingerTree.Code.read,rd,a,b] at ptr

theorem empty_saved (delivery : Shipment hs ranks d p H node x S n s t J xs work)
    (base : Base H y) (old : LocatorStack.Stack H y.base []) :
    LocatorStack.Stack J y.base [] := by
  obtain ⟨_,_,_,path,more,_⟩ := delivery.stage
  obtain ⟨_,_,_,_,_,_,bottom,sent,_,_⟩ := path.path
  obtain ⟨_,_,walk,g,image,fixed⟩ := sent.trace
  have clean := walk.sound (Prepare.Sound.initial bottom)
  have rd : FingerTree.Code.read H y.base 5=some .nil := old.down.1
  have live := read_live rd
  have seen := (clean.stay _ live (base_quiet base) 5 (.inl (by decide))).trans rd
  have here := Lift.renamed_read image seen
  rw [fixed _ (bottom.keys live)] at here
  exact ⟨⟨Extends.read more here,trivial⟩,trivial,by simp,old.unique⟩

theorem sweep_empty (h : Cleanup.History hs ranks d node L H J S T bs)
    (base : Base H y) (old : LocatorStack.Stack H y.base []) :
    Base J y ∧ LocatorStack.Stack J y.base [] := by
  induction h with
  | nil => exact ⟨base,old⟩
  | erase del _ _ _ ih =>
    obtain ⟨_,_,_,_,delivery,_⟩ := del.issued
    exact ih (base_row delivery base) (empty_saved delivery base old)

theorem Split.empty (res : Split hs ranks d node leaf frame X Y l s H m mate t J k next bs)
    (tree : Family hs ranks ∅ d H l node X) (third : Family hs ranks ∅ d H r i B)
    (prior : Site.Earlier d H l.lines r.lines (fun _ => [])) :
    Site.Based d J (l.lines∪r.lines) (fun _ => []) := by
  obtain ⟨G,ext,_,log⟩ := res.issued
  intro q hq
  have base : Base H ⟨0,d.base q,q⟩ := (Finset.mem_union.mp hq).elim
    (old_point tree) (old_point third)
  obtain ⟨v,rd,a,b⟩ := base
  exact sweep_empty (y:=⟨0,d.base q,q⟩) log ⟨_,ext _ _ rd,a,b⟩
    (JoinFork.stack_extend (prior q hq) ext)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
