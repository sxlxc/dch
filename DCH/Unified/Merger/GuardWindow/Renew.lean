module

public import DCH.Unified.Merger.GuardWindow.Relink
public import DCH.Unified.Merger.MergerBands.Sound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Direction
open PhysMergerWindow SymbolicCreate PointerBridgeSearch

abbrev Width := CreateRegs + Renew.Regs
def channel (i : Fin CreateRegs) : Fin Width :=
  Banks.right CreateRegs Renew.Regs (Banks.right 16 _ (Banks.right 16 _ (Banks.right 16 _ i)))

def routine := Banks.feed Tape.replace Relink.loop (channel cOutFresh) 9

structure Plan where
  v : Renew.Port
  m : Renew.Port
  b : Renew.Port
  r : Fin CreateRegs → Word
  d : Fin CreateRegs → Word
  w : Renew.Window
  spent : Rows 10
  chain : Rows 10
  addr : ℕ → ℕ
  model : SymbolicBridgeSearch.SymSearchChain
  j : Links
  stored : PtrChainStored chain addr model j
  paired : Link.Reciprocal model.length j
  retire : Tape.Spent r spent

variable (a : Plan)
def Plan.cost := Tape.price a.spent.keys.card a.w + 3 + (47*a.w.gaps.length+1)
def Plan.ports :=
  (Banks.store (Banks.store a.r (Renew.args a.v a.m a.b a.d ∅).reg ∅).reg
    (fun _ : Fin 16 => Word.nil) ∅).reg

structure Ready (a : Plan) (h : Rows 10) (pool : Finset Point) (f rest : Rows 10) : Prop where
  heap : h = a.spent ∪ f
  sep : a.spent.Disjoint f
  localTapes : Tape.Fenced a.v a.m a.b a.d f a.w (a.chain ∪ rest)
  apart : a.chain.Disjoint rest
  inside : a.w.InPool pool
  indexed : Relink.Aligned (a.chain ∪ rest) a.addr a.model.length a.w.result.2

structure Done (a : Plan) (rest : Rows 10) (t : Store (Width+16) 10) : Prop where
  sound : ∀ᶠ param in levels, a.w.Sound param
  result : ∃ (u : Renew.Machine) (guards cuts g : Rows 10) (ps : List Relink.Pair),
    Renew.Installed u a.w (a.chain ∪ rest) guards cuts ∧
    t.reg (Fin.castAdd 16 (channel cOutSaved)) = u.reg cOutSaved ∧
    t.reg (Fin.castAdd 16 (channel cOutFresh)) = u.reg cOutFresh ∧
    t.heap = g ∪ (guards ∪ cuts ∪ rest) ∧ g.Disjoint (guards ∪ cuts ∪ rest) ∧
    g.keys = a.chain.keys ∧ ps.length = cuts.keys.card ∧
    PtrChainStored g a.addr a.model (Relink.update a.j ps) ∧
    Link.Reciprocal a.model.length (Relink.update a.j ps)

theorem runs {h pool f rest} (ready : Ready a h pool f rest) :
    ∃ t, routine.Runs ⟨a.ports,h⟩ t a.cost (h.keys.card+4*a.w.size) ∧ Done a rest t := by
  obtain ⟨post,x,y,z,u,guards,cuts,run,installed⟩ :=
    Tape.replace_runs a.retire ready.sep ready.localTapes
  obtain ⟨ads,keys,nd,_,small,⟨top,_⟩,cells⟩ := installed.shortcuts
  let extra := guards ∪ cuts ∪ rest
  have inc : Seed.Contains cuts extra := by
    intro i r lk
    exact (Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr
      (Finmap.mem_of_lookup_eq_some lk)))).trans (under installed.apart lk)
  obtain ⟨ps,path,len⟩ := Relink.path_of_cells cells ready.indexed inc
  have cap : ps.length = cuts.keys.card := by rw [keys,List.toFinset_card_of_nodup nd,len]
  obtain ⟨dg,_⟩ := rows_disjoint_union_right.mp installed.sep
  have dis := rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dg,ready.apart⟩
  have eq : u.heap = a.chain ∪ extra := by
    rw [installed.heap,← rows_union_assoc,rows_union_comm dg,rows_union_assoc]
  let v := Banks.store post (Renew.args x.reg y.reg z.reg u.reg u.heap).reg u.heap
  let start := (⟨fun _ => Word.nil,u.heap⟩ : Mem).put 9 (v.reg (channel cOutFresh))
  have arg : start.reg 9 = Arena.front ads .nil := by
    simp only [start,Store.put,Function.update_self,v,channel,Renew.args,Banks.right_reg,top]
  obtain ⟨t,g,go,out,sep,same,stored,paired⟩ :=
    Relink.loop_runs (s:=start) path a.stored a.paired eq dis arg (by simp +decide [start,Store.put])
  have tr := Banks.feed_runs (b:=fun _ => Word.nil) (channel cOutFresh) 9 run go
  have le : u.size ≤ (a.spent ∪ f).keys.card+4*a.w.size := run.output_size
  rw [ready.heap]
  refine ⟨_,tr.mono (by unfold Plan.cost;omega) ?_,Renew.Window.sound ready.inside,
    u,guards,cuts,g,ps,installed,?_,?_,out,sep,same,cap,stored,paired⟩
  · change max _ (max u.size u.size) ≤ _;omega
  all_goals simp only [Banks.left_reg,channel,Renew.args,Banks.right_reg]

end Direction

end DCH.Unified.Merger.GuardWindow
