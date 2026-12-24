module
public import DCH.Unified.Merger.TieBookWrapper.Flip
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

open Tie.Book (scope mem_scope)
variable {M : DisjointPaddedMerger} {d : Directory} {dir k r : ℕ} {I : Inputs}
  {f c b : Heap} {m u y : Name} {w l : Word} {H : Finset Point} {p : Point} {side : Bool}
  {L : List Point}
local notation "J" => I.replace side p L
local notation "mid_" => Tie.prepare I H side p
local notation "G" => Tie.retire (Tie.prepare I H side p) side p

def resumeBook : Micro := .seqList [.copy 11 9,.read 9 1 5]
def complete : Code := .seq 8 (resumeBook.toRoutine 8) (.seq 8 deliver (finish.toRoutine 8))

theorem complete_runs {s : Mem} (legal : I.Legal) (flags : Tie.Flags I H)
    (edit : LegalReplace I side p L) (gone : p ∉ L)
    (ds : DirStored10 d f (I.points ∪ L.toFinset)) (nf : dir ∉ f)
    (core : M.CoreRep d r (J) (G) y k c)
    (ret : Returned (values d (J) (G) y) s.heap c (b ∪ tailHeap f dir r w)
      (s.reg 0) (delivered I (J) p))
    (bk : Book (values d I (mid_) u) (scope I) m b w)
    (bf : b.Disjoint (tailHeap f dir r w)) (ptr : s.reg 10 = .ptr (m p)) (top : s.reg 11 = .ptr dir)
    (stable : ∀ q ∈ I.visible, q ≠ p → y q = u q) :
    ∃ t m', complete.Runs s t (47*(I.report J).length+43) (s.size+2*(I.report J).length) ∧
      Output M d dir (J) k t f m' (I.report J) ∧
      ∀ q ∈ I.visible, q ∈ (J).visible → m' q = m q := by
  obtain ⟨a,e,sep,cf,tape⟩ := ret.parts
  have x : Split s.heap a (c ∪ (b ∪ tailHeap f dir r w)) := ⟨e,sep⟩
  have rd : s.heap.lookup dir = some (header r w) := by
    rw [e];exact rightRead sep (rightRead cf (rightRead bf (Finmap.lookup_insert _)))
  let z := (s.put 9 (.ptr dir)).put 5 w
  have ev : resumeBook.exec s = some z := by
    simp +decide [resumeBook,Step.seqList,Step.exec,Store.put,z,top,rd,header,mkRow]
  have go : (resumeBook.toRoutine 8).Runs s z 3 s.size := (Step.sound _ _ ev).1
  obtain ⟨b0,ac,cf'⟩ := x.rotate cf bf
  obtain ⟨a0,bc⟩ := b0.swap ac
  have sub := afterSub legal edit gone
  have same (q) (mq : q ∈ I.visible) (ne : q ≠ p) :
      values d (J) (G) y q = values d I (mid_) u q := by
    simp only [values,stable q mq ne,Tie.retain_leader edit mq ne
      (H:=mid_) (K:=G) (Tie.retire_other ne)]
  have inj (q) (mq : q ∈ (J).points) : d.base p = d.base q → p = q :=
    ds.2 (Finset.mem_union_left _ (Tie.visible_point edit.exposed)) (sub mq)
  obtain ⟨j,g,run,out,reg,keep⟩ := deliver_runs (s:=z) edit a0 bc
    (by simpa +decide [z,Store.put] using tape)
    (by simpa +decide [z,Store.put] using bk) (by simp +decide [z,Store.put,ptr])
    (fun _ => rfl) rfl same inj
  obtain ⟨t,last,ans⟩ := finish_runs edit.result (flags.after legal edit gone) core
    (growDir ds sub (fun _ _ => id)) cf' nf (by rw [reg];simp +decide [z,Store.put]) out
  have sz := go.output_size
  have sj := run.output_size
  exact ⟨t,g,(Routine.seq_runs 8 go (Routine.seq_runs 8 run last)).mono (by omega) (by omega),
    ans,keep⟩

def patch (M : DisjointPaddedMerger) (side : Bool) : Machine M :=
  seq ((M.replaceCore side).bank 6) (embed M complete)

theorem patch_runs {s : State M} {ids : List ℕ} (legal : I.Legal) (flags : Tie.Flags I H)
    (edit : LegalReplace I side p L) (gone : p ∉ L) (ds : DirStored10 d f (I.points ∪ L.toFinset))
    (a : Ready M d dir I (mid_) k m p l (view s) f) (pkt : Packet10 d f l L ids) (nd : ids.Nodup) :
    ∃ t m' k' work, (patch M side).Runs s t work (rate M*(volume I+L.length)+f.keys.card) ∧
      Output M d dir (J) k' (view t) f m' (I.report J) ∧
      (∀ q ∈ I.visible, q ∈ (J).visible → m' q = m q) ∧
      work+k' ≤ k+M.C*(1+L.length+(I.report J).length)+47*(I.report J).length+44 := by
  obtain ⟨r,u,c,b,w,core,bk,x,bf,top,cur⟩ := a.parts
  have lift := growFrame bf a.fresh
  rw [← a.packet] at pkt
  obtain ⟨j,y,k',g,cost,run,_,rep,ret,stable,fee⟩ := M.replaceCore_runs side p L (body s) _ ids
    core legal flags edit gone (flags.target edit.present) x.eq x.sep
    (growDir ds (Finset.Subset.refl _) lift) top cur (growPacket pkt lift) nd
  obtain ⟨z,one,h,e0,_,e10,e11,_⟩ := call_runs run
  obtain ⟨v,m',go,out,keep⟩ := complete_runs (s:=view z) legal flags edit gone ds a.fresh rep
    (by rw [h,e0];exact ret) bk bf (e10.trans a.pivot) (e11.trans a.root) stable
  obtain ⟨t,two,eq⟩ := embed_runs go
  rw [← eq] at out
  have sz := one.output_size
  have frame := frameSize bk bf a.fresh
  have size := reportSize (afterSub legal edit gone)
  refine ⟨t,m',k',_,(Routine.seq_runs (bank M 8) one two).mono le_rfl ?_,out,keep,by omega⟩
  rw [rate,Nat.add_mul,Nat.mul_assoc,sizeView];omega

end DCH.Unified.Merger.TieBookWrapper
