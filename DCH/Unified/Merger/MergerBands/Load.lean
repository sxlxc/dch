module

public import DCH.Unified.Merger.MergerBands.Patch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Patch
open SymbolicApply PerturbBridge

def literal (p : TaggedPoint) : Step 16 10 :=
  .seqList [.const p.pt.1 3,.const p.pt.2 4,.const p.tag.code 5]

def pad : List TaggedPoint → CertRefine.Program
  | [] => Routine.skip 16 10
  | p::ps => .seq 8 ((literal p).toRoutine 8) (.seq 8 (push.toRoutine 8) (pad ps))

theorem pad_runs {s : Mem} {h f : Rows 10} {xs : List Entry}
    (a : Acc s h f xs) (ps : List TaggedPoint) :
    ∃ t g ys, (pad ps).Runs s t (18*ps.length) (s.size+ps.length) ∧
      Acc t g f ys ∧ ys.map Prod.snd = ps.reverse ++ xs.map Prod.snd ∧ t.reg 0 = s.reg 0 := by
  induction ps generalizing s h xs with
  | nil => exact ⟨s,h,xs,Routine.skip_runs s,a,rfl,rfl⟩
  | cons p ps ih =>
    let u := ((s.put 3 (.scalar p.pt.1)).put 4 (.scalar p.pt.2)).put 5 (.scalar p.tag.code)
    have read : ((literal p).toRoutine 8).Runs s u 5 s.size :=
      (Step.sound _ _ (by simp [literal,Step.seqList,Step.exec,u])).1
    have start : Acc u h f xs := by
      refine ⟨?_,a.heap,a.sep,by simp +decide [u,Store.put,a.nil]⟩
      rw [show u.reg 1 = s.reg 1 by simp +decide [u,Store.put]];exact a.toChain
    obtain ⟨v,g,j,step,acc,keep,_⟩ := push_runs start p
      (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put]) (by simp [u,Store.put])
    obtain ⟨t,k,ys,go,ok,order,save⟩ := ih acc
    have sz := step.output_size
    have eq : u.size = s.size := rfl
    exact ⟨t,k,ys,(Routine.seq_runs 8 read (Routine.seq_runs 8 step go)).mono
      (by rw [List.length_cons];omega) (by rw [List.length_cons];omega),ok,by simp [order],
      save.trans (keep.trans (by simp +decide [u,Store.put]))⟩

def finish : CertRefine.Program := reverseSpine 4 1 0 2 8

theorem finish_runs {s : Mem} {h f : Rows 10} {xs : List Entry} (a : Acc s h f xs) :
    ∃ t g, finish.Runs s t (9*xs.length+5) s.size ∧ t.heap = g ∪ f ∧
      g.Disjoint f ∧ Chain g (t.reg 0) xs.reverse := by
  obtain ⟨t,g,run,heap,sep,keys,path,fields,_⟩ := reverseSpine_runs 4 1 0 2 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a.heap a.sep a.keys a.nd a.path
  rw [List.length_map] at run
  refine ⟨t,g,run,heap,sep,by simp [keys,a.keys],by simpa using a.nd,
    by rw [List.map_reverse];exact path,?_,?_⟩
  · intro x m
    obtain ⟨r,l,u,v,w⟩ := a.points _ (List.mem_reverse.mp m)
    obtain ⟨q,rd,eq⟩ := fields _ _ l
    exact ⟨q,rd,(eq 0 (by decide)).trans u,(eq 1 (by decide)).trans v,(eq 2 (by decide)).trans w⟩
  intro i r lk j addr ptr
  have m : i ∈ g.keys := Finmap.mem_of_lookup_eq_some lk
  rw [keys] at m
  obtain ⟨q,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  obtain ⟨v,rd,eq⟩ := fields _ _ l
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  by_contra ne
  exact ne (a.fields _ _ l _ _ ((eq j ne).symm.trans ptr))

def build (tag : Tag) (pre post : List TaggedPoint) : CertRefine.Program :=
  .seq 8 Copy.init (.seq 8 (pad pre) (.seq 8 (loop tag) (.seq 8 (pad post) finish)))

/-- The only constants in the padded calls are the fixed boundary tags.
Every ordinary vertex is loaded through the caller's base directory. -/
theorem build_runs {s : Mem} {d : Directory} {U : Finset Point} {ps : List Point} {ads : List ℕ}
    (tag : Tag) (pre post : List TaggedPoint) (dir : DirStored10 d s.heap U)
    (sub : ∀ p ∈ ps, p ∈ U) (pkt : Packet10 d s.heap (s.reg 0) ps ads) :
    let n := pre.length + ps.length + post.length
    ∃ t g ys, (build tag pre post).Runs s t (32*n+13) (s.size+n) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ Chain g (t.reg 0) ys ∧
      ys.map Prod.snd = pre ++ tagged tag ps ++ post ∧ g.keys.card = n ∧
      t.reg 0 = patchNextWord ys ∧ PatchListRows t.heap (t.reg 0) ys := by
  let u := (s.put 8 .nil).put 1 .nil
  have init : Copy.init.Runs s u 3 s.size :=
    (Routine.seq_runs 8 (rClear_runs s 8) (rClear_runs (s.put 8 .nil) 1)).mono le_rfl
      (max_le le_rfl le_rfl)
  have empty : Acc u ∅ s.heap [] := by
    refine ⟨⟨by simp,by simp,?_,by simp,by simp⟩,by simp [u,Store.put],
      fun _ m _ => Finmap.notMem_empty m,by simp +decide [u,Store.put]⟩
    change u.reg 1 = .nil; simp [u,Store.put]
  obtain ⟨v,_,_,before,b,ord,save⟩ := pad_runs empty pre
  obtain ⟨w,_,_,read,c,seq,_⟩ := loop_runs tag dir sub
    (s:=v) (ads:=ads) (by rw [save];simpa [u,Store.put] using pkt) b
  obtain ⟨z,_,xs,after,a,order,_⟩ := pad_runs c post
  obtain ⟨t,g,rev,heap,sep,chain⟩ := finish_runs a
  have result : xs.reverse.map Prod.snd = pre ++ tagged tag ps ++ post := by
    simp [order,seq,ord]
  have len : xs.length = pre.length + ps.length + post.length := by
    simpa [tagged,Nat.add_assoc] using congrArg List.length result
  have inc : Seed.Contains g t.heap := fun _ _ l => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l]
  have us : u.size = s.size := rfl
  have a₁ := before.output_size
  have a₂ := read.output_size
  have a₃ := after.output_size
  refine ⟨t,g,xs.reverse,(Routine.seq_runs 8 init (Routine.seq_runs 8 before
    (Routine.seq_runs 8 read (Routine.seq_runs 8 after rev)))).mono (by omega) (by omega),
    heap,sep,chain,result,?_,chain.stored inc⟩
  rw [chain.keys,List.toFinset_card_of_nodup chain.nd,List.length_map,List.length_reverse,len]

def packetRoutine (side : Bool) := build (Seed.label side) [] []

def sideRoutine (side : Bool) :=
  let rim := if side then Tie.Layer.hidden else Tie.Layer.outer
  let fence := if side then Tie.Layer.gate else Tie.Layer.inner
  build (Seed.label side) [guardPt rim false,guardPt fence false]
    [guardPt fence true,guardPt rim true]

def source (I : Inputs) (side : Bool) := if side then east I else west I

theorem sideRoutine_runs {s : Mem} {d : Directory} {I : Inputs} {ads : List ℕ}
    (side : Bool) (dir : DirStored10 d s.heap I.points)
    (pkt : Packet10 d s.heap (s.reg 0) (I.side side) ads) :
    let n := (I.side side).length + 4
    ∃ t g ys, (sideRoutine side).Runs s t (32*n+13) (s.size+n) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ Chain g (t.reg 0) ys ∧
      ys.map Prod.snd = source I side ∧ g.keys.card = n ∧
      t.reg 0 = patchNextWord ys ∧ PatchListRows t.heap (t.reg 0) ys := by
  let rim := if side then Tie.Layer.hidden else Tie.Layer.outer
  let fence := if side then Tie.Layer.gate else Tie.Layer.inner
  obtain ⟨t,g,ys,run,heap,sep,chain,order,card,more⟩ :=
    build_runs (Seed.label side) [guardPt rim false,guardPt fence false]
      [guardPt fence true,guardPt rim true] dir (fun _ m => Tie.side_in m) pkt
  simp only [List.length_cons,List.length_nil] at run card
  rw [show 0+1+1+(I.side side).length+(0+1+1) = (I.side side).length+4 by omega] at run card
  refine ⟨t,g,ys,run,heap,sep,chain,?_,card,more⟩
  cases side <;> simp [order,source,east,west,wrap,rim,fence,tagged,Seed.label,Inputs.side]

end Patch
end DCH.Unified.Merger.MergerBands
