module
public import DCH.Unified.Merger.DisjointCoreCreate.CellPrepare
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

open Archive Back
namespace Cell

def choose (j : Fin 38) (f : Kind → Code) : Code := ifEq j 24 (f .equality) (f .established)
def dispatch (d : Bool) := choose 22 (fun l => choose 23 (fun r => (makeSite d l r).bank 3))
def build (d : Bool) : Code := .seq 8 prepare (dispatch d)

variable {s u : State} {I : Inputs} {x : Data} {d : Bool} {p : Params}
  {g : SymbolicCreate.SymGap} {m : ℕ} {vs : List Loc} {a b : EndSpec} {f : Heap}
  {ss : List SiteData} {r : ℝ}

theorem choose_runs {f : Kind → Code} {c : Kind} {j : Fin 38} {k n : ℕ}
    (z : s.reg 24 = .scalar 0) (flag : s.reg j = .scalar c.code)
    (kind : c = .equality ∨ c = .established) (go : (f c).Runs s u k n) :
    (choose j f).Runs s u (k+1) (max s.size n) := by
  rcases kind with rfl|rfl
  · exact ifEq_true (flag.trans z.symm) go
  exact ifEq_false (by rw [flag,z];norm_num [Kind.code]) go

theorem dispatch_runs (a₀ : Ready I x d p g s u a b vs m)
    (ord : ((x.lane d).map (Payload.key r)).Pairwise (· < ·))
    (rad : s.reg 37 = .scalar r) (old : ChainAt f s.heap (s.reg 0) ss) :
    ∃ t, ∃ z : SiteData, (dispatch d).Runs u t
      ((treeRate+78)*(1+vs.length)+111) (s.size+2*vs.length+7) ∧
      ChainAt f t.heap (t.reg 0) (z::ss) ∧ z.inner = vs ∧ z.polarity = d ∧
      Inserted s.heap t.heap (firstId ss) z a b r ∧ t.reg 37 = .scalar r ∧
      Tracks p x d (t.reg 35) (t.reg 36) (g.lo.evalX p) m := by
  obtain ⟨_,_,win⟩ := a₀.window
  have sub := ord.sublist (win.sub.map (Payload.key r))
  have top_ : ChainAt f u.heap (u.reg 34) ss := by rw [a₀.same,a₀.head];exact old
  obtain ⟨t,z,go,out,inner,side,ins⟩ := prepend_runs d a₀.args a₀.path (a₀.radius.trans rad) sub top_
  have run := (makeSite d a.kind b.kind).bank_runs (u.extra (R:=35) (K:=3)) go
  rw [lower,Store.extend_base] at run
  let v := t.extend (u.extra (R:=35) (K:=3))
  have keep (i : Fin 3) : v.reg (Fin.natAdd 35 i) = u.reg (Fin.natAdd 35 i) := by
    simp [v,Store.extend,Store.extra]
  obtain ⟨l,h,zero⟩ := a₀.flags
  have one := choose_runs (f:=fun k => (makeSite d a.kind k).bank 3) zero h win.high.kind run
  have two := choose_runs (f:=fun k => choose 23 (fun j => (makeSite d k j).bank 3))
    zero l win.low.kind one
  have sz : u.size = s.size := by rw [Store.size,a₀.same];rfl
  change Inserted u.heap _ _ _ _ _ _ at ins
  rw [a₀.same] at ins
  refine ⟨v,z,two.mono le_rfl ?_,out,inner,side,ins,(keep 2).trans (a₀.saved.trans rad),?_⟩
  · change max u.size (max u.size (u.size+2*vs.length+7)) ≤ _;omega
  rw [show v.reg 35 = u.reg 35 from keep 0,show v.reg 36 = u.reg 36 from keep 1]
  exact a₀.cursors

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
