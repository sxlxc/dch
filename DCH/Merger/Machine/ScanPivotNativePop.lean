module

public import DCH.Merger.Machine.ScanPivotNativeTrailing
public import DCH.Merger.LocalClipRoof
import Mathlib.Tactic

/-! Pop the end of either source with no prior knowledge of the output. Eligibility mentions only the old visible chain and the two old source lists. The algorithm can reveal a long previously hidden run under the removed bridge. -/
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

namespace Tangent

theorem pop_legal (old : I.Legal) (dis : exclusive I) (seen : p∈I.visible)
    (src : I.side d=left++[p]) :
    LegalReplace I d p [] ∧ p∉I.side (!d) ∧ exclusive (I.replace d p []) := by
  have present : p∈I.side d := by simp [src]
  have own := old.side_canonical d
  have valid := (BaseChain.of_canonical own).increasing
  rw [src] at valid
  have ne : p∉left := fun h => ((List.pairwise_append.mp valid).2.2 _ h _ List.mem_cons_self).false
  have rem : (I.replace d p []).side d=left := by
    rw [Solo.side_after,src,splice_at _ _ _ _ ne,List.append_nil,List.append_nil]
  have order : UpperChain left.toFinset=left :=
    Overlay.window_canonical (P:=[]) (R:=[p]) (T:=(I.side d).toFinset) (by rw [List.nil_append,←own,src])
  have next : (I.replace d p []).side d=UpperChain ((I.replace d p []).side d).toFinset :=
    by rw [rem,order]
  have subset : ((I.replace d p []).side d).toFinset⊆(I.side d).toFinset := by
    rw [rem,src]
    exact fun _ h => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h))
  refine ⟨⟨present,seen,?_,upperClosure_mono subset⟩,?_,?_⟩
  · cases d
    · exact ⟨next,old.2⟩
    · exact ⟨old.1,next⟩
  · intro opp
    cases d
    · exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr present) (List.mem_toFinset.mpr opp)
    · exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr opp) (List.mem_toFinset.mpr present)
  · cases d
    · exact Disjoint.mono_left subset dis
    · exact Disjoint.mono_right subset dis

theorem pop_ready (old : I.Legal) (dis : exclusive I) (seen : p∈I.visible)
    (src : I.side d=left++[p]) (before : ∀q∈left.getLast?,q∈I.visible) :
    LegalReplace I d p [] ∧ p∉I.side (!d) ∧ exclusive (I.replace d p []) ∧
    Run I (I.replace d p []) p := by
  obtain ⟨legal,away,post⟩ := pop_legal old dis seen src
  have gone : p∉(I.replace d p []).points := by
    rw [←side_union _ d,Solo.other_after,Finset.mem_union,List.mem_toFinset,List.mem_toFinset]
    exact fun hit => hit.elim (Tie.erased old legal (by simp)) away
  exact ⟨legal,away,post,of_trailing legal gone (of_visible_predecessor old src before)⟩

theorem pop_runs (initial : Stored D dir l r A B I start s.heap)
    (slot : s.reg 0=.ptr i) (entry : FingerTree.Code.read s.heap i 3=some (.ptr (start p)))
    (empty : s.reg 1=.nil) (dis : exclusive I) (seen : p∈I.visible)
    (src : I.side d=left++[p]) (before : ∀q∈left.getLast?,q∈I.visible) :
    let report := I.report (I.replace d p [])
    ∃t es loc,(Init.dispatch update).Runs s t (281+127*report.length)
      (s.size+report.length) ∧ (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p [] start loc := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨legal,away,post,one⟩ := pop_ready ready.legal dis seen src before
  have arg := align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp seen)))
  have packet : Packet D s.heap [] (s.reg 1) := ⟨[],empty,trivial,rfl,by simp⟩
  obtain ⟨t,loc,go,out⟩ := Init.dispatch_runs (code:=update)
    (cost:=272+37*([] : List Point).length+127*(I.report (I.replace d p [])).length) initial ready rfl slot
    (by rw [arg];exact entry) arg packet legal away
    (fun _ init_ current root pkt => update_runs init_ current root pkt legal (by simp) away post (by simp) one)
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at go
  exact ⟨t,es,loc,go.mono (by omega) le_rfl,⟨reg,ready⟩,out⟩

end Tangent

namespace Init
theorem Primed.pop (c : Primed h s.heap D I dir xs)
    (slot : s.reg 0=.ptr x.addr) (hx : x∈xs) (point : x.point=p)
    (empty : s.reg 1=.nil) (dis : exclusive I) (seen : p∈I.visible)
    (src : I.side d=left++[p]) (before : ∀q∈left.getLast?,q∈I.visible) :
    let report := I.report (I.replace d p [])
    ∃t loc,(dispatch Tangent.update).Runs s t (281+127*report.length)
      (s.size+report.length) ∧ Answer c t d p [] loc := by
  obtain ⟨legal,away,post,one⟩ := Tangent.pop_ready c.ready.legal dis seen src before
  have packet : Packet D s.heap [] (s.reg 1) := ⟨[],empty,trivial,rfl,by simp⟩
  simpa using c.search slot hx point packet legal (by simp) away post (by simp) one

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
