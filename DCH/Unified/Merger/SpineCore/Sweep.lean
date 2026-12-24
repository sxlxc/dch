module
public import DCH.Unified.Merger.SpineCore.Loop
public import DCH.Unified.Merger.SpineCore.Paths
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open TieBookWrapper (Mem Micro Code)
open FingerTree24Mut (Step)
namespace Clear

def load : Micro := .seqList [.clear 8,.read 9 0 10,.read 9 1 11,.read 9 4 12,
  .read 9 5 13,.read 9 6 14,.read 9 7 15]

def sweep : Code := .seq 8 (load.toRoutine 8)
  (.seq 8 (pass 10 .lane) (.seq 8 (pass 11 .lane) (.seq 8 (pass 12 .site)
  (.seq 8 (pass 13 .site) (.seq 8 (pass 14 .cut) (pass 15 .cut))))))

variable {x : Data} {r : ℕ} {s : Mem} {base g h f : Heap} {tab : IncidentTable}

structure Heads (x : Data) (s : Mem) : Prop where
  nil : s.reg 8 = .nil
  a : s.reg 10 = head (jobs x false .lane)
  b : s.reg 11 = head (jobs x true .lane)
  c : s.reg 12 = head (jobs x false .site)
  d : s.reg 13 = head (jobs x true .site)
  e : s.reg 14 = head (jobs x false .cut)
  f : s.reg 15 = head (jobs x true .cut)

theorem load_runs (cur : s.reg 9 = .ptr r) (lk : s.heap.lookup r = some (headerRow x)) :
    ∃ t, (load.toRoutine 8).Runs s t 13 s.size ∧ t.heap = s.heap ∧
      t.reg 9 = .ptr r ∧ Heads x t := by
  let v := headerRow x
  let t := ((((((s.put 8 .nil).put 10 (v 0)).put 11 (v 1)).put 12 (v 4)).put 13
    (v 5)).put 14 (v 6)).put 15 (v 7)
  have ev : load.exec s = some t := by
    simp +decide [load,Step.exec,Step.seqList,Store.put,cur,lk,t,v]
  refine ⟨t,(Step.sound _ _ ev).1.mono (by decide) le_rfl,rfl,cur,rfl,?_,?_,?_,?_,?_,?_⟩
  all_goals simp +decide [t,v,Store.put,DisjointCore.headerRow,head,jobs,Function.comp_def,
    laneEntry,siteEntry,cutEntry]

theorem sweep_runs (live : LiveGraph x r base g tab) (a : Mask g h (schedule x))
    (lk : h.lookup r = some (headerRow x)) (sp : Split s.heap h f) (cur : s.reg 9 = .ptr r) :
    ∃ t, sweep.Runs s t (16*(schedule x).length+37) s.size ∧
      Split t.heap g f ∧ t.reg 9 = .ptr r := by
  obtain ⟨y,go,hp,ptr,hd⟩ := load_runs cur (sp.read lk)
  rw [←hp] at sp
  unfold schedule at a
  obtain ⟨z,_,one,out,m,k⟩ := pass_runs 10 a (paths live false .lane) sp hd.a hd.nil
  obtain ⟨v,_,two,o,n,l⟩ := pass_runs 11 m (paths live true .lane) out
    ((k 11 (by decide)).trans hd.b) ((k 8 (by decide)).trans hd.nil)
  have kl := k.trans l
  obtain ⟨w,_,three,u,q,i⟩ := pass_runs 12 n (paths live false .site) o
    ((kl 12 (by decide)).trans hd.c) ((kl 8 (by decide)).trans hd.nil)
  have ki := kl.trans i
  obtain ⟨j,_,four,p,b,c⟩ := pass_runs 13 q (paths live true .site) u
    ((ki 13 (by decide)).trans hd.d) ((ki 8 (by decide)).trans hd.nil)
  have kc := ki.trans c
  obtain ⟨d,_,five,e,rest,keep⟩ := pass_runs 14 b (paths live false .cut) p
    ((kc 14 (by decide)).trans hd.e) ((kc 8 (by decide)).trans hd.nil)
  have kd := kc.trans keep
  obtain ⟨t,_,six,end_,done,save⟩ := pass_runs 15 rest (paths live true .cut) e
    ((kd 15 (by decide)).trans hd.f) ((kd 8 (by decide)).trans hd.nil)
  rw [done.restore] at end_
  refine ⟨t,(Routine.seq_runs 8 go (Routine.seq_runs 8 one (Routine.seq_runs 8 two
    (Routine.seq_runs 8 three (Routine.seq_runs 8 four (Routine.seq_runs 8 five six)))))).mono
    ?_ ?_,end_,((kd.trans save) 9 (by decide)).trans ptr⟩
  · simp only [schedule,List.length_append,List.length_map,List.length_nil]
    omega
  have := go.output_size
  have := one.output_size
  have := two.output_size
  have := three.output_size
  have := four.output_size
  have := five.output_size
  omega

end Clear

end DCH.Unified.Merger.SpineCore
