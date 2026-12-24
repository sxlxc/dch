module

public import DCH.Merger.Machine.ScanPivotNativeClipRim
import Mathlib.Tactic

/-! Both finite and unbounded endpoint cases are selected by the saved guard, never by an uncomputed report. Hidden prefixes, hidden suffixes, wholly hidden packets and a new mixed bridge after a fully visible packet are all supported. -/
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

namespace Clip

def Allowed (I J : Inputs) (p : Point) (L : List Point) : Prop :=
  Crossing.Span I J p L ∨ I.report J⊆L

theorem silent (empty : I.report J=[]) : Allowed I J p L := .inr (by simp [empty])

theorem unchanged_side (old : I.Legal) (legal : LegalReplace I d p L) (empty : I.side (!d)=[])
    (gone : p∉L) : Allowed I target_ p L := by
  obtain ⟨u,v,cut⟩ := List.append_of_mem legal.present
  exact .inr (by rw [(Solo.edit_geometry old legal empty cut gone).2.1])

theorem empty_packet (legal : LegalReplace I d p []) (eligible : Allowed I (I.replace d p []) p []) :
    Tangent.Run I (I.replace d p []) p := by
  rcases eligible with full|clipped
  · exact Crossing.span_nil.mp full
  · exact Tangent.of_silent legal (by simpa using clipped)

theorem window (legal : LegalReplace I d p L) (eligible : Allowed I target_ p L)
    (cut : I.visible=left++p::right) :
    ∃mid arc g,fresh_=mid++arc ∧ (mid=L ∨ arc=[] ∧ mid⊆L) ∧
      ∀q∈arc++right.head?.toList,q∈(target_).side g := by
  rcases eligible with ⟨arc,eq,all_⟩|clipped
  · obtain ⟨g,one⟩ := all_ left right cut
    exact ⟨L,arc,g,eq,.inl rfl,one⟩
  · cases right with
    | nil => exact ⟨fresh_,[],false,(List.append_nil _).symm,.inr ⟨rfl,clipped⟩,by simp⟩
    | cons q qs =>
        have mem : q∈I.visible := cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have inc := upperChain_increasing I.points
        change List.Pairwise _ I.visible at inc
        rw [cut] at inc
        have lt : p.1<q.1 := (List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 q List.mem_cons_self
        obtain ⟨g,hq⟩ := Retained.visible_owned _ (legal.survivors mem (fun eq => lt.ne' (congrArg Prod.fst eq)))
        exact ⟨fresh_,[],g,(List.append_nil _).symm,.inr ⟨rfl,clipped⟩,by simpa using hq⟩

def choose (d : Bool) : Routine 10 9 := .branch (.equal 5 0) (resolve (rim d)) (resolve (pick d))

theorem choose_runs (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left right loc)
    (old : I.Legal) (legal : LegalReplace I d p L) (gone : p∉L)
    (missing : p∉(target_).points) (dis : exclusive target_) (ne : L≠[]) (ok : Allowed I target_ p L) :
    ∃n : Memory,(choose d).Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩
      (213+82*L.length+76*(fresh_).length) w.heap.keys.card ∧ Repaired w n target_ loc := by
  let s : Local := ⟨w.regs,w.heap⟩
  obtain ⟨mid,arc,g,report,shape,one⟩ := window legal ok snap.old
  have subset : mid⊆L := shape.elim (fun eq => eq ▸ List.Subset.refl _) (fun x => x.2)
  have first q (hq : q∈mid) := Tie.inserted old legal gone (subset hq)
  cases right with
  | nil =>
    obtain ⟨n,run,out⟩ := repair (chooser:=rim d) snap legal missing dis report
      (rim_runs update snap ne report shape) first one
    have check : (Comparison.equal 5 0).target s=some true := by
      simp [Comparison.target,s,snap.hi,snap.nil_,Publish.encode]
    have go := Routine.branch_runs (P:=resolve (rim d)) (Q:=resolve (pick d)) check run
    exact ⟨n,go.mono (by omega) (max_self _).le,out⟩
  | cons q qs =>
    obtain ⟨n,run,out⟩ := repair (chooser:=pick d) snap legal missing dis report
      (pick_runs update snap ne report shape) first one
    have check : (Comparison.equal 5 0).target s=some false := by
      simp [Comparison.target,s,snap.hi,snap.nil_,Publish.encode]
    have go := Routine.branch_runs (P:=resolve (rim d)) (Q:=resolve (pick d)) check run
    exact ⟨n,go.mono (by omega) (max_self _).le,out⟩

theorem nonempty_runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (ne : L≠[]) (ok : Allowed I target_ p L) :
    ∃t es loc,(replace (choose d) d).Runs s t (353+119*L.length+127*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨t,loc,run,result⟩ := end_to_end initial ready rfl align_ arg root packet legal gone away
    dis private_ cut (choose d) (213+82*L.length+76*(fresh_).length)
    (fun _ _ _ _ _ _ u snap => choose_runs u snap ready.legal legal gone
      (absent ready legal gone away) dis ne ok)
  rw [clock_closed] at run
  exact ⟨t,es,loc,run.mono (by omega) le_rfl,⟨reg,ready⟩,result⟩

end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
