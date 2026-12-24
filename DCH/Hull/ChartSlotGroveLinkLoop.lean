module

public import DCH.Hull.ChartSlotGroveLinkOne
import Mathlib.Tactic

/-! The visible interval alone determines both the scan and its exact cost, with no work on surviving occurrences. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace ReturnLinks
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




def Paired (H : Rows 9) (X Y : List Merger.Physical.Cell) (child root : ℕ) :=
  List.Forall₂ (fun x y => x.point=y.point ∧ aligned H x y child root) X Y

theorem cons_scan (a : Scanned H J [x,y]) (b : Scanned J K (X++Y)) :
    Scanned H K ((x::X)++(y::Y)) := by
  have merged := a.append b
  refine ⟨merged.1,?_,merged.2.2⟩
  intro i hi
  apply merged.2.1
  simp only [List.map_cons,List.map_append,List.mem_append,List.mem_cons,
    List.map_nil,List.not_mem_nil] at hi ⊢
  tauto

theorem aligned_copy (prior : aligned H x y child root) (a : Scanned H J X)
    (nx : x.addr∉ids X) (ny : y.addr∉ids X) : aligned J x y child root := by
  unfold aligned Wire.word FingerTree.Code.read
  rw [a.2.1 _ nx,a.2.1 _ ny];exact prior

theorem mark_same (lx : x.addr∈H.keys) (ly : y.addr∈H.keys) (off : i≠y.addr) :
    Wire.word (mark H x y child root) i 5=Wire.word H i 5 := by
  have live : x.addr∈(Wire.marked H y.addr (.ptr root) (.ptr x.addr)).keys := by
    simp [Wire.marked,set_keys,lx]
  have same := Wire.marked_read (v:=.ptr root) (w:=.ptr x.addr) ly i 5
  unfold Wire.word at same
  unfold Wire.word mark
  rw [set_read live,same]
  simp [off]

theorem walk_runs (s : Store 16 9)
    (cur : Cursor s child root (nextAt (ids X) lo) (nextAt (ids Y) hi) hi)
    (left : Links s.heap 1 (ids X) lo) (right : Links s.heap 1 (ids Y) hi)
    (stop : ∀i∈ids Y,Word.ptr i≠hi)
    (nd : (ids (X++Y)).Nodup)
    (same : X.map Merger.Physical.Cell.point=Y.map Merger.Physical.Cell.point) :
    ∃t,walk.Runs s t (15*X.length+1) s.size ∧ Fixed s t ∧
      Scanned s.heap t.heap (X++Y) ∧ Paired t.heap X Y child root ∧
      ∀i,i∉ids Y → Wire.word t.heap i 5=Wire.word s.heap i 5 := by
  induction X generalizing s Y with
  | nil =>
    have eq : Y=[] := List.map_eq_nil_iff.mp same.symm
    subst Y
    have halt : gate.target s=some false := by
      simp [gate,Comparison.target,cur.on_,cur.one,flagWord,nextAt,ids]
    exact ⟨s,Routine.while_done halt,fun _ _ => rfl,Scanned.same _,List.Forall₂.nil,fun _ _ => rfl⟩
  | cons x X ih =>
    cases Y with
    | nil => simp at same
    | cons y Y =>
      have end_ := stop y.addr List.mem_cons_self
      have active : gate.target s=some true := by
        simp [gate,Comparison.target,cur.on_,cur.one,flagWord,nextAt,ids,end_]
      obtain ⟨hp,tail⟩ := List.cons.inj same
      rw [ids,List.map_append,List.map_cons,List.map_cons,List.nodup_append] at nd
      obtain ⟨a,b,dis⟩ := nd
      have ne : x.addr≠y.addr := dis _ List.mem_cons_self _ List.mem_cons_self
      obtain ⟨u,step,hold,frame,paired,effect,rest⟩ :=
        next_runs (x:=x) (y:=y) cur left.1 right.1 ne
      have unique : (ids (X++Y)).Nodup := by
        rw [ids,List.map_append,List.nodup_append]
        exact ⟨(List.nodup_cons.mp a).2,(List.nodup_cons.mp b).2,
          fun _ h _ k => dis _ (.tail _ h) _ (.tail _ k)⟩
      obtain ⟨t,loop,keep,more,all_,outside⟩ := ih u rest
        (left.2.copy (fun _ _ => frame.2.2 _ _ (by decide) (by decide)))
        (right.2.copy (fun _ _ => frame.2.2 _ _ (by decide) (by decide)))
        (fun i hi => stop i (.tail _ hi)) unique tail
      have size : u.size=s.size := congrArg Finset.card frame.1
      refine ⟨t,(Routine.while_step (reg:=0) active step loop).mono (by simp;omega) (by omega),
        hold.trans keep,cons_scan frame more,List.Forall₂.cons ⟨hp,aligned_copy paired more ?_ ?_⟩ all_,?_⟩
      · rw [ids,List.map_append]
        exact fun h => (List.mem_append.mp h).elim (List.nodup_cons.mp a).1
          (fun h => dis _ List.mem_cons_self _ (.tail _ h) rfl)
      · rw [ids,List.map_append]
        exact fun h => (List.mem_append.mp h).elim (fun h => dis _ (.tail _ h) _ List.mem_cons_self rfl)
          (List.nodup_cons.mp b).1
      · intro i off
        rw [outside i (fun h => off (.tail _ h)),effect]
        exact mark_same (read_live left.1) (read_live right.1) (fun e => off (List.mem_cons.mpr (.inl e)))

end ReturnLinks
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
