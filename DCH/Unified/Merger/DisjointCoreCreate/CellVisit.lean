module
public import DCH.Unified.Merger.DisjointCoreCreate.CellHistory
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate Bridge Anchors Back Bands MergerBands.Gaps
namespace Cell

variable {x : Data} {I J : Inputs} {t : Params} {d : Bool} {r : ℝ} {gs : List SymGap}
  {g : SymGap} {f h : Heap} {s : Bank} {peak c : ℕ}

def Progress (I J : Inputs) (x : Data) (t : Params) (d : Bool) (r : ℝ) (f : Heap)
    (peak : ℕ) (gs : List SymGap) (u : State) (k c : ℕ) :=
  u.size + 7*mass (J.side d).toFinset t gs ≤ peak ∧ u.reg 37 = .scalar r ∧
  ∃ n, k+4+credit n (mass (J.side d).toFinset t gs) ≤ c ∧
    (∀ g ∈ gs, Tracks t x d (u.reg 35) (u.reg 36) (g.hi.evalX t) n) ∧
    ∃ us ss, cells I d = gs ++ us ∧ ChainAt f u.heap (u.reg 0) ss ∧
      History I x d r f u.heap us ss

theorem step (sources_ : Sources I x) (pr : Projection x I J t) (body : Assembled x h) (inc : HeapSub h f)
    (ord : ((x.lane d).map (Payload.key r)).Pairwise (· < ·))
    (a : Running I J x t d r f peak (gs++[g]) s c)
    (lo : MergerInit.Retain.Col (Origins.book I x d) s.heap (s.reg (Bands.work 4)) g.lo) (hi : MergerInit.Retain.Col (Origins.book I x d) s.heap (s.reg (Bands.work 5)) g.hi) :
    ∃ u k, (visit d).Runs s u (k+4) peak ∧ frozen s u ∧
      Progress I J x t d r f peak gs (view u) k c := by
  have room_ := a.room
  rw [mass_snoc] at room_
  refine visit_runs (Post:=fun u k => Progress I J x t d r f peak gs u k c) (by omega) ?_
  intro v hp head l y rad low high
  have mem : g ∈ gs++[g] := by simp
  obtain ⟨n,price,cs⟩ := a.remaining
  obtain ⟨xs,ss,eq,old,history⟩ := a.saved
  have src : HeapSub h v.heap := by rw [hp];exact fun _ _ i => a.inc _ _ (inc _ _ i)
  have input : Input I t x d v g n :=
    ⟨sources_,by rw [l,y];exact cs _ mem,(a.plan.ends _ mem).1,(a.plan.ends _ mem).2,a.plan.width _ mem,
      by rw [hp,low];exact lo,by rw [hp,high];exact hi⟩
  have start_ : ChainAt f v.heap (v.reg 0) ss := by rw [hp,head];exact old
  obtain ⟨u,m,z,run,out,add,save,next_,le⟩ := build_runs pr body src input ord (rad.trans a.radius) start_
  rw [hp] at add
  have len := add.size pr
  have sz : v.size = s.size := by rw [Store.size,hp];rfl
  have limit := run.output_size
  refine ⟨u,_,run.mono le_rfl (by omega),by omega,save,m,?_,?_,g::xs,z::ss,?_,out,.cons history add⟩
  · rw [price,mass_snoc];exact pay _ _ _ _ _ le len
  · intro i e
    exact next_.lower ((List.pairwise_append.mp a.plan.order).2.2 i e _ List.mem_cons_self)
  rw [eq,List.append_assoc,List.singleton_append]

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
