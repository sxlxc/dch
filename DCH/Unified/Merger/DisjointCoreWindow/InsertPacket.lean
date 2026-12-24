module
public import DCH.Unified.Merger.DisjointCoreWindow.InsertEntry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

variable {s : ArchivePath.State} {a f : Heap} {es : Entries} {n : ℕ}
  {right : Bool} {w stop : Word} {vs : List Loc}

/-- The hardware walks right for append and left for prepend. The list
index is always the packet in increasing source order. -/
inductive Trail (f : Heap) (right : Bool) (stop : Word) : Word → List Loc → Prop
  | nil : Trail f right stop stop []
  | step {w vs v} (src : Link f right v w) (ne : Word.ptr v.addr ≠ stop)
      (tail : Trail f right stop w vs) :
      Trail f right stop (.ptr v.addr) (add (!right) v vs)

def attach {α : Type} (right : Bool) (xs ys : List α) :=
  if right then ys ++ xs else xs ++ ys

theorem attach_step (right : Bool) (vs : List Loc) (v : Loc) (es : Entries) :
    attach right ((add (!right) v vs).map rawEntry) es =
      attach right (vs.map rawEntry) (add right (rawEntry v) es) := by
  cases right <;> simp [add,attach]

theorem attach_order {v : Loc}
    (ord : ((attach right (vs.map rawEntry) (add right (rawEntry v) es)).map Prod.fst).Pairwise
      (· < ·)) : extendsOrder right v.point.pt.1 es := by
  intro e m
  cases right
  · simp only [attach,add,Bool.false_eq_true,ite_false,List.map_append,List.map_cons] at ord
    exact (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ (List.mem_map.mpr ⟨e,m,rfl⟩)
  simp only [attach,add,ite_true,List.map_append] at ord
  exact (List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.2 _
    (List.mem_map.mpr ⟨e,m,rfl⟩) _ List.mem_cons_self

def insertPacket (right : Bool) := repeatWhileNeq 37 38 8 (insertEntry right)

theorem insertPacket_runs (path : Trail f right stop w vs)
    (tree : Rep (s.reg 0) (s.reg 24) (s.reg 25) es n a) (sp : Split s.heap a f)
    (cur : s.reg 37 = w) (end_ : s.reg 38 = stop)
    (ord : ((attach right (vs.map rawEntry) es).map Prod.fst).Pairwise (· < ·)) :
    ∃ t q g work, (insertPacket right).Runs s t work
        (max s.size (f.keys.card+2*(es.length+vs.length)+1)) ∧
      Split t.heap g f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) (attach right (vs.map rawEntry) es) q g ∧
      work + fastSplitter.openPhi (attach right (vs.map rawEntry) es) q ≤
        fastSplitter.openPhi es n + (fastSplitter.C+8)*vs.length + 1 ∧
      t.reg 37 = stop ∧ ∀ i : Fin 124, 32 ≤ i.val → i ≠ 37 → t.reg i = s.reg i := by
  induction path generalizing es s a n with
  | nil =>
    have go : (insertPacket right).Runs s s 1 s.size := whileNeq_done (cur.trans end_.symm)
    rw [show attach right ([].map rawEntry) es = es by cases right <;> simp [attach]]
    exact ⟨s,n,a,1,go.mono le_rfl (le_max_left ..),sp,tree,by omega,cur,fun _ _ _ => rfl⟩
  | @step w vs v src ne tail ih =>
    rw [attach_step] at ord ⊢
    obtain ⟨u,p,h,k,go,part,rep,fee,pos,keep⟩ :=
      insertEntry_runs tree sp cur src (attach_order ord)
    obtain ⟨t,q,g,j,run,out,final,paid,done_,save⟩ :=
      ih rep part pos ((keep 38 (by decide) (by decide)).trans end_) ord
    have diff : s.reg 37 ≠ s.reg 38 := by rw [cur,end_];exact ne
    have len : (add (!right) v vs).length = vs.length+1 := by cases right <;> simp [add]
    have count : (add right (rawEntry v) es).length = es.length+1 := by cases right <;> simp [add]
    refine ⟨t,q,g,_,(whileNeq_step diff go run).mono le_rfl ?_,out,final,?_,done_,
      fun i m e => (save i m e).trans (keep i m e)⟩
    · have bound := go.output_size
      rw [len,count];omega
    rw [len,Nat.mul_succ];omega

end PacketSite
end DCH.Unified.Merger.DisjointCoreWindow
