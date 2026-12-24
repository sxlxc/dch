module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteAccounting
import Mathlib.Tactic

/-! Input size and live reports telescope along every legal execution, including replacements which retain the old point. -/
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

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ}

def count (I : Inputs) := I.left.length+I.right.length

def packetSize : List Request → ℕ
  | [] => 0
  | e::es => e.packet.length+packetSize es

theorem visible_count (I : Inputs) : I.visible.length≤count I := by
  have nd : I.visible.Nodup :=
    (upperChain_increasing I.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  have sub : I.visible⊆I.left++I.right := by
    intro q vis
    exact List.mem_append.mpr (Swing.side_or (d:=false) vis)
  simpa [count] using List.Nodup.length_le_of_subset nd sub

theorem count_delta (ok : I.Legal) (legal : LegalReplace I d p L) :
    count target_+1=count I+L.length := by
  have local_ : ((target_).side d).length+1=(I.side d).length+L.length := by
    obtain ⟨A,B,cut⟩ := List.append_of_mem legal.present
    have order := (BaseChain.of_canonical (ok.side_canonical d)).increasing
    rw [cut] at order
    have no : p∉A := fun h =>
      lt_irrefl _ ((List.pairwise_append.mp order).2.2 _ h _ List.mem_cons_self)
    rw [Solo.side_after,cut,splice_at _ _ _ _ no]
    simp only [List.length_append,List.length_cons];omega
  have both (J : Inputs) : count J=(J.side d).length+(J.side (!d)).length := by
    cases d <;> simp [count,Inputs.side,add_comm]
  rw [both,both I,Solo.other_after];omega

theorem report_delta (ready : Ready a I dir l r A B es)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) :
    I.visible.length+(fresh_).length≤(target_).visible.length+1 := by
  by_cases keep : p∈L
  · have one := Solo.retain_one ready.legal legal keep
    have id_ (xs : List Point) : splice p [p] xs=xs := by
      induction xs with
      | nil => rfl
      | cons z zs ih => by_cases h : z=p <;> simp [splice,h,ih]
    have same : target_=I := by cases d <;> simp [Inputs.replace,one,id_,Inputs.write,Inputs.side]
    have zero : I.report I=[] := List.filter_eq_nil_iff.mpr (fun _ h no => of_decide_eq_true no h)
    simp [same,zero]
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  have now : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice (absent ready legal keep away) legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  rw [cut,now]
  simp only [List.length_append,List.length_cons]
  omega

theorem totals (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped) :
    count after.input+jobs.length=count before.input+packetSize jobs ∧
    before.input.visible.length+volume before.input jobs≤
      after.input.visible.length+jobs.length+2*packetSize jobs := by
  induction run with
  | nil => simp [packetSize,volume]
  | cons head _ ih =>
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    have delta := count_delta ready.legal head.eligible.edit
    have show_ := report_delta ready head.eligible.edit head.eligible.away
    rw [head.update] at ih
    simp only [volume,Request.volume,Request.next,Request.output,packetSize,List.length_cons] at ih ⊢
    omega

theorem space (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped) :
    peak+before.input.visible.length≤before.heap.keys.card+count before.input+3*packetSize jobs := by
  have bounds := totals run
  have visible := visible_count after.input
  have maximum := run.bounds.2.2.2.2.1
  omega

end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
