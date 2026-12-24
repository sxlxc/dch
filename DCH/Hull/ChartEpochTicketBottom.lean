module

public import DCH.Hull.ChartEpochTicketDescend
import Mathlib.Tactic

/-! The registered deletion prefix runs through the two terminal mergers, with the real locator reply and a joint cost. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

variable {scope : Option (Finset ℕ)}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ}

open Slot.Primary
open SingletonEdit.Join (potential)
variable {big : 256≤j} {live : p∈a.data.live}

open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical.SourceSplice (firstWord headAddr ptr)
variable {n : ℕ} {I J : Merger.Inputs} {a₀ b₀ : Desk}

theorem BottomCall.delivered {S : Finset Point} (call : BottomCall hs p S a₀ b₀ n I J dir x H mate z inner) :
    ∃side,Merger.LegalReplace I side p [] ∧ J=I.replace side p [] ∧
      ∃before,Merger.LegalReplace before false p (I.report J) ∧
        before.report (before.replace false p (I.report J))=I.report J ∧
        ∃L k next loc,∃fresh right : List Merger.Physical.Cell,Descent.Ready b₀ L next k inner ∧
          Kept H z mate L k next ∧
          fresh.map Merger.Physical.Cell.point=I.report J ∧
          JoinDelete.Physical.LocatorPublication.Published L loc fresh ∧
          ((I.report J).map loc).map (SingletonEdit.read L)=(I.report J).map some ∧
          b₀.reg 0=firstWord fresh (headAddr right) ∧ b₀.reg 1=ptr (headAddr right) := by
  obtain ⟨node,cell,M,L,k,next,e,_,_,_,_,_,ready,kept,_,out,rfl,rfl⟩ := call
  obtain ⟨_,path⟩ := out.run
  obtain ⟨legal,eq,reply⟩ := path.result.reply
  obtain ⟨_,_,_,_,_,_,right,fresh,entries,_,_,_,_,_,_,_,_,_,_,visible,published,decoded,lo,hi,_⟩ :=
    path.result.stored
  refine ⟨_,path.legal,rfl,_,legal,?_,L,k,next,locate entries,fresh,right,ready,kept,
    visible,published,decoded,lo,hi⟩
  exact (congrArg _ eq).trans reply

def Bank.toBottom (Y : Bank W) : Routine (9+K) 6 :=
  .seq (port 0) (handoff W.erase (Y.branchWith Owner.routeTree)) (Y.callDesk Grove.strike)

set_option maxRecDepth 4096 in
theorem Bank.Staged.toBottom (big : 256≤j) (live : p∈a.data.live)
    (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A (BlockImage.satisfies (Grove.Cover a)))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (arg : Argument s p)
    (seen : Visible a p live) (many : 1<(Owner.removedLines a p live).card) :
    let l := (Owner.Solo.prior a p live).length
    ∃t r n,∃I J : Merger.Inputs,
      let work := Epoch.Registry.rate*(j+1)+8*j+35*l+45*n+1092*(I.report J).length+2159
      Y.toBottom.Runs s t work (s.size+l+8*(I.report J).length) ∧
      Y.Bottom a p big live r t frame c f scope A n I J ∧ n+1<a.data.count ∧
      (∀i,(∀d,Y.saved d≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → t.extra i=s.extra i) ∧
      work+potential J=potential I+Epoch.Registry.rate*(j+1)+8*j+35*l+45*n+2159 := by
  have bottom : ¬Owner.rankZero a p live := by
    intro low
    rw [Owner.removedLines,Owner.leaf_lines a p live low,Finset.card_singleton] at many
    exact Nat.lt_irrefl _ many
  obtain ⟨r,start,saved,opened⟩ := prior.begin_tree big live eq dis arg seen bottom
  obtain ⟨t,n,I,J,call,done_,height,paid⟩ := opened.bottom many
  have full := Routine.seq_runs (port 0) start call
  have size := start.output_size
  exact ⟨t,r,n,I,J,full.mono (by omega) (by omega),done_,height,
    fun i hi ho hl hp ha => (done_.2.2 i hi).trans (saved i hi ho hl hp ha),by omega⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
