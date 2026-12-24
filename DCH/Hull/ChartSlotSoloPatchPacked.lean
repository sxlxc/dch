module

public import DCH.Hull.ChartSlotSoloPatch
public import DCH.Hull.ChartSlotSoloCounted
import Mathlib.Tactic

/-! Execute both publication scans in the six-field arena without allocation. The domain proof removes the simulator's renaming at all live addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Patch
open JoinDelete.Physical
open Merger.Physical (head Chain)
open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open RecordFields

set_option maxRecDepth 4096 in
theorem splice_effect : Growing LeafRemove.splice :=
  ((Lift.checkedBlocks Merger.Physical.SourceSplice.setup (by decide)).link
    (Lift.checkedBlocks (Merger.Physical.SourceRows.blocks false) (by decide)) _).link
    (Lift.checkedBlocks Merger.Physical.SourceSplice.blocks (by decide)) _

theorem sweep_effect (a b : Fin 9) : Growing (FieldSweep.program a b) := by
  apply Lift.Checked.loop (p:=FieldSweep.action a b)
  exact Lift.straight _ rfl

theorem count_effect : Growing HullCount.fixCount := by
  have steps : Growing (⟨HullCount.loop.length,HullCount.loop.first,HullCount.loop.code⟩ : Routine 10 9) := by
    apply Lift.Checked.loop (p:=HullCount.one)
    exact Lift.straight _ rfl
  exact (script_effect true _ _).seq (steps.seq (script_effect true _ _) _) _

theorem effect : Growing program := by
  have splice : Growing SlotSplice.program :=
    (script_effect true _ _).seq ((sweep_effect _ _).seq (splice_effect.seq
      ((script_effect true _ _).seq ((sweep_effect _ _).seq (script_effect true _ _) _) _) _) _) _
  exact splice.seq count_effect _

theorem fixed {g : Names} (emb : Embeds g ∅ J K) (closed : Lift.Closed J)
    (id_ : ∀i∈J.keys,g i=i) : K=J := by
  apply Finmap.ext_lookup;intro i
  by_cases mem : i∈J.keys
  · obtain ⟨r,rd⟩ := Finmap.mem_iff.mp mem
    have same : HeapFrame.row g r=r := by
      funext f
      rw [row_apply]
      cases h : r f with
      | ptr j => exact congrArg Word.ptr (id_ j (closed _ _ rd f j h))
      | nil | scalar => rfl
    have got := emb.localRow i _ rd
    rw [id_ i mem,same] at got
    exact got.trans rd.symm
  have no : i∉K.keys := by
    rw [emb.keys]
    intro hit
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hit).resolve_left (by simp))
    rw [id_ j hj] at eq
    exact mem (eq ▸ hj)
  rw [Finmap.lookup_eq_none.mpr no,Finmap.lookup_eq_none.mpr mem]

variable {s : Lift.Host 10} {m frame : Rows 6} {mate : ℕ → ℕ}
  {node : ℕ} {pre post xs : List Cell}

theorem packed (initial : Lift.Start s m frame H mate) (data : Counted H node (pre++x::post))
    (chain : Merger.Physical.Chain H 1 xs) (valid : ∀c∈xs,∃a,FingerTree.Code.read H c.addr 3=some (.ptr a))
    (apart : (xs.map Cell.addr).Disjoint (node::(pre++x::post).map Cell.addr))
    (slot : s.reg 0=.ptr x.addr) (head_ : s.reg 1=head xs) (root : s.reg 9=.ptr node) :
    ∃t k K next,(Lift.program program).Runs s t (168*xs.length+364) s.size ∧
      Lift.Start t k frame K next ∧ Lift.Kept H m mate K k next ∧
      Installed H K node pre post xs x ∧
      t.reg 0=firstWord xs (headAddr post) ∧ t.reg 3=ptr (headAddr post) ∧
      t.reg 6=.ptr x.addr ∧ t.reg 9=.ptr node := by
  obtain ⟨u,go,done_,first,stop,old,header⟩ := program_runs (s:=Lift.window s H)
    data.chain data.count chain valid apart slot head_ root
  obtain ⟨t,k,g,K,next,run,res⟩ := Lift.translated effect go initial.ready initial.data
  have live := Lift.opened_out go initial.ready effect
  have id_ (i) (hi : i∈u.heap.keys) : g i=i := res.held i (done_.keys ▸ hi)
  have same := fixed res.image live.1 id_
  have opened := Lift.renamed_opened (a:=u) live res.image
  have eq : t.reg ∘ Lift.reg=HeapFrame.row g u.reg := funext res.heap.ports
  have reg (i : Fin 10) : t.reg (Lift.reg i)=u.reg i := by
    rw [res.heap.ports,row_apply]
    cases h : u.reg i with
    | ptr j => exact congrArg Word.ptr (id_ j (live.2 i j h))
    | nil | scalar => rfl
  refine ⟨t,k,K,next,run.mono (by omega) ?_,⟨by rw [eq];exact opened,by rw [eq];exact res.heap⟩,
    res.retains,same.symm ▸ done_,(reg 0).trans first,(reg 3).trans stop,(reg 6).trans old,(reg 9).trans header⟩
  change s.size+2*(H.keys.card-H.keys.card)≤_
  omega

end Patch

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
