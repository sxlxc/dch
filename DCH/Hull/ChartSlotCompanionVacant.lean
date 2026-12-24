module

public import DCH.Hull.ChartSlotCompanionAnchor
import Mathlib.Tactic

/-! The old empty extractor owns no input point. This fact is preserved by every ascent and by the return-packet copy. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}


open Lift.Companion (allocate allocated growing_allocate)
open Grove.Upward (readable External)
open PointerMachine.RecordFields
open FingerTree.Code.Link
variable {u v : Lift.Raw 26} {base : ℕ}

variable {t : Lift.Companion.Packed 16} {back : Rows 6} {next : ℕ → ℕ}

open Grove (Family)

variable {src : Driver}

open Grove Grove.Prepare Grove.Prepare.Operand.Index
open Parametric Kinetic
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rel : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rel φ C} {ranks : Finset ℕ}
  {x y : Cell} {node n : ℕ} {xs : List (Finset Point)} {work : ℕ}
  {before after_ : Descent.Machine} {last_ : Destination hs ranks d p K}
  {mid dst : ExtractorMove.Mem} {out : Block rel}

open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.SourceSplice (Extends.read)

def Vacant (d : JoinDelete.Physical.Directory) (H : Rows 9) (node : ℕ) (S : Finset Point) :=
  ∀p∈S,readable d H p ∧ ∀j,FingerTree.Code.read H node 4=some (.ptr j) →
    FingerTree.Code.read H (d.base p) 2≠some (.ptr j)

theorem Vacant.grow (old : Vacant d H node S) (ex : Extends H J) (inside : node∈H.keys) :
    Vacant d J node S := by
  intro p hp
  obtain ⟨⟨a,b⟩,off⟩ := old _ hp
  refine ⟨⟨Extends.read ex a,Extends.read ex b⟩,?_⟩
  intro j h bad
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp inside
  obtain ⟨t,lk,_⟩ := Option.map_eq_some_iff.mp a
  apply off j
  · simpa only [FingerTree.Code.read,ex _ _ rd,rd] using h
  simpa only [FingerTree.Code.read,ex _ _ lk,lk] using bad

theorem coord_inactive (coord : readable d H p) (y : Point) : ¬ActiveRow H (d.base p) y := by
  rintro ((⟨(_|_),_⟩)|_)
  · rename_i h
    obtain ⟨i,rd,_⟩ := h
    cases Option.some.inj (coord.1.symm.trans rd)
  · rename_i h
    obtain ⟨_,i,rd,_⟩ := h
    cases Option.some.inj (coord.2.symm.trans rd)
  · rename_i h
    cases Option.some.inj (coord.1.symm.trans h.1)

theorem crossed (old : Vacant d H node S)
    (route : Journey hs ranks d p H node x S n before after_ J xs work) :
    Vacant d J node S := by
  obtain ⟨t,L,K,e,ys,cost,bottom,go,_,_⟩ := route.path
  obtain ⟨r,_,path,g,image,fixed⟩ := go.trace
  have sound := path.sound (Sound.initial bottom)
  have one (eq : n=0) : Anchor H (caller t L).heap node := by
    subst n
    exact bottom_anchor bottom
  obtain ⟨i,a,b⟩ := climbed_anchor path one
  have held (k) (h : k∈H.keys) := fixed k (bottom.keys h)
  obtain ⟨z,rd,tag⟩ := Option.map_eq_some_iff.mp b
  have head := image.localRow _ _ rd
  rw [held _ (read_live a)] at head
  intro y hy
  obtain ⟨coord,off⟩ := old y hy
  refine ⟨route.stable coord,?_⟩
  intro j hj bad
  have same : g i=j := by
    rw [FingerTree.Code.read,head,Option.map_some,row_apply,tag,HeapFrame.word] at hj
    exact Word.ptr.inj (Option.some.inj hj)

  have live := read_live coord.1
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (sound.keys live)
  have post := image.localRow _ _ lk
  rw [held _ live] at post
  have tag_ : row 2=.ptr i := by
    rw [FingerTree.Code.read,post,Option.map_some,row_apply,←same] at bad
    cases h : row 2 <;> simp [h,HeapFrame.word] at bad
    exact congrArg Word.ptr bad
  apply off i a
  change Wire.word H (d.base y) 2=_
  rw [←sound.stay _ live (fun y _ => coord_inactive coord y) 2 (.inl (by decide))]
  exact Option.map_eq_some_iff.mpr ⟨row,lk,tag_⟩

theorem delivered (old : Vacant d H node S)
    (route : Upward.Shipment hs ranks d p H node x S n before after_ J xs work) :
    Vacant d J node S := by
  obtain ⟨_,_,_,stage,more,_⟩ := route.stage
  obtain ⟨_,_,_,cnt,_⟩ := stage.output.stored
  exact (crossed old stage).grow more (read_live cnt.chain.forward.1)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
