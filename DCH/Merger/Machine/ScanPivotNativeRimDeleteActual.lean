module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteEdit
import Mathlib.Tactic

/-! A terminal deletion includes retirement of any reciprocal reference, regardless of which input owns the pivot. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.RimDelete
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
def edit (d : Bool) : Routine 10 9 := .seq 0 (Memo.retire.code 0) (replace (rebuild d) d)

theorem actual (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (empty_ : L=[]) (cut : I.visible=left++[p]) :
    ∃t es loc,(edit d).Runs s t (1800+37*L.length+551*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ (spliced f p L) ∧ Table t.heap target_ loc (spliced f p L) := by
  obtain ⟨reg,es,ready,agree⟩ := initial.1.expose
  have gone : p∉L := by simp [empty_]
  obtain ⟨U,V,view⟩ := Tie.split ready.legal legal gone
  have missing := absent ready legal gone away
  have now : (target_).visible=left++fresh_++[] :=
    JoinDelete.chain_splice missing legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  obtain ⟨skip,plan⟩ := Trim.survey ready.legal legal dis view cut now
  obtain ⟨b,go,a,h,r9,writes,table⟩ := retire_exec law tab
    (upperVertices_subset _ (mem_upperChain.mp legal.exposed)) arg
  have house := writes.stored initial
  obtain ⟨g,es',old,align_⟩ := house.1.expose
  obtain ⟨t,loc,run,result,output,new_,fields⟩ := inner house law table old rfl align_ (a.trans arg)
    (r9.trans root) (by rw [h];exact writes.packet packet) legal gone away dis private_ cut view plan empty_ rfl
  have size : b.size=s.size := congrArg Finset.card writes.size
  rw [size] at run
  have fee : Memo.retire.cost≤19 := by decide +kernel
  have transfer {i : ℕ} (ne : i∉owned dir l r A B es) :=
    private_rows ready agree old align_ ne
  refine ⟨t,es,loc,(Routine.seq_runs 0 (Memo.retire.sound 0 go).1 run).mono (by omega) (by omega),
    ⟨reg,ready⟩,⟨size ▸ result.size,result.stable,result.valid,result.output,?_,?_⟩,?_,new_,fields⟩
  · obtain ⟨C,E,after,pkt,change⟩ := result.resident
    refine ⟨C,E,after,pkt,?_⟩
    unfold PrivateChange at change ⊢
    rw [writes.size] at change
    exact change
  · intro i hi ne
    exact (result.frame _ (writes.size ▸ hi) (transfer ne)).trans (writes.before ready agree ne)
  · intro cells hd ch i hi
    simpa [writes.size] using (output cells hd ch i hi).imp_right (not_imp_not.mp transfer)


end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
