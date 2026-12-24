module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedPath
import Mathlib.Tactic

/-! Discard all work dividers, then splice only the hull edges between the neighbors of the removed vertex. This remains valid if some jobs reinstall exterior guard bridges. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace IndexedHull

open Hull (Edge Field PointAt Frame)
variable {x : Data} {j : Bypasses} {s : Mem} {h f g : Heap} {a b c : ℕ}
  {es : List Edge} {zs : List Job}

def discard : Micro := .seqList [.read 1 6 7,.free 1,.copy 7 1]
def drain : TieBookWrapper.Code := repeatWhileNeq 1 8 8 (discard.toRoutine 8)
def traverse : TieBookWrapper.Code := .seq 8 drain walk
def program (flip : Bool) := Banks.join traverse (Hull.finish flip) 8

theorem drain_runs (sp : Split s.heap h g) (boxes : Hull.Boxes f g zs)
    (top : s.reg 1 = boxHead zs) (nil : s.reg 8 = .nil) :
    ∃ t, drain.Runs s t (7*zs.length+1) s.size ∧ Split t.heap h f ∧
      t.reg 0 = s.reg 0 ∧ t.reg 2 = s.reg 2 ∧ t.reg 8 = s.reg 8 := by
  induction zs generalizing s g with
  | nil =>
    have eq : g = f := boxes
    subst g
    exact ⟨_,whileNeq_done (top.trans nil.symm),sp,rfl,rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨_,lk,_,_,next_⟩ := boxes.1
    have rd := TieBookWrapper.rightRead sp.sep lk
    rw [←sp.eq] at rd
    let u : Mem := ⟨((s.put 7 (boxHead zs)).put 1 (boxHead zs)).reg,s.heap.erase z.box⟩
    have cur : s.reg 1 = .ptr z.box := top
    have ev : discard.exec s = some u := by
      simp +decide [discard,Step.seqList,Step.exec,cur,rd,next_,Finmap.mem_of_lookup_eq_some rd,
        Store.put,u]
    have one : (discard.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ ev).1
    have part : Split u.heap h (g.erase z.box) := Hull.releaseBox sp (Finmap.mem_of_lookup_eq_some lk)
    obtain ⟨t,run,out,p,q,v⟩ := ih part boxes.2 rfl nil
    have diff : s.reg 1 ≠ s.reg 8 := by simp [cur,nil]
    have sz := one.output_size
    exact ⟨_,(whileNeq_step diff one run).mono (by simp only [List.length_cons];omega)
      (by omega),out,p,q,v⟩

structure Input (flip : Bool) (x : Data) (j : Bypasses) (z : Hull.Window)
    (zs : List Job) (v : TieBookWrapper.Data) (ps : List Point) (H h f : Heap) : Prop where
  route : Path x h z.pre z.post (z.edges v ps)
  tracks : Tracks x j h
  tape : ∃ g, Split H h g ∧ Hull.Boxes f g zs
  ready : Hull.Ready z v ps h
  one : flip = true → ps.length = 1

theorem program_runs {flip x j z zs v ps H h f}
    (a : Input flip x j z zs v ps H h f) :
    ∃ t, (program flip).Runs ⟨hullArgs z zs,H⟩ t
      (7*zs.length+46*ps.length+34) (H.keys.card+ps.length) ∧
      t.reg (Banks.right 16 16 9) = .ptr z.root ∧
      Delivery flip v ps t.heap (z.heap v ps h) f (t.reg (Banks.right 16 16 0)) ∧
      ∀ e ∈ z.edges v ps, Hull.Field (z.heap v ps h) e.1 9 (.ptr e.2) ∧
        Hull.Field (z.heap v ps h) e.2 8 (.ptr e.1) := by
  obtain ⟨g,sp,tape⟩ := a.tape
  obtain ⟨y,one,part,cur,post,nil⟩ := drain_runs (s:=⟨z.walk zs,H⟩) sp tape rfl rfl
  obtain ⟨u,two,out⟩ := walk_runs a.route a.tracks part cur post nil
  have sz : y.size ≤ H.keys.card := one.output_size
  have su : u.heap.keys.card ≤ y.size := two.output_size
  have call := (Routine.seq_runs 8 one two).mono le_rfl (max_le le_rfl sz)
  obtain ⟨t,run,root,out⟩ := Hull.finish_runs flip a.ready out a.one
  have len : (z.edges v ps).length = ps.length+1 := by
    simpa [Hull.Window.edges,Hull.ids] using congrArg List.length (Hull.ends z.pre z.post (Hull.ids v ps)).1
  refine ⟨_,(Banks.runs 8 call run).mono (by omega)
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right (su.trans sz) _)),?_,?_,
    fun _ m => a.ready.links m⟩
  · rw [Banks.right_reg];exact root
  rw [Banks.right_reg];exact out

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
