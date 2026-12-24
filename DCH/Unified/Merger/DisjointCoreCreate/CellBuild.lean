module
public import DCH.Unified.Merger.DisjointCoreCreate.CellDispatch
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

open Archive Back Bridge SymbolicCreate
namespace Cell

structure Added (I : Inputs) (x : Data) (d : Bool) (g : SymGap) (before after_ : Heap)
    (ss : List SiteData) (z : SiteData) (r : ℝ) : Prop where
  side : z.polarity = d
  install : ∃ a b p q, Back.Window I x d g a b p q z.inner ∧
    Inserted before after_ (firstId ss) z a b r

variable {I J : Inputs} {x : Data} {d : Bool} {p : Params} {g : SymGap} {n : ℕ}
  {r : ℝ} {f h k : Heap} {ss : List SiteData} {s : State} {z : SiteData}

theorem Added.matches (a₀ : Added I x d g h k ss z r) (pr : Projection x I J p)
    (G : Finset Shortcut) (ok : Anchors.Faithful I d p (J.side d).toFinset (J.side (!d)).toFinset G) :
    Matches p (J.side d).toFinset (J.side (!d)).toFinset G (project p g) z := by
  obtain ⟨_,_,_,_,win,ins⟩ := a₀.install
  obtain ⟨_,layers,_⟩ := ins.rows
  obtain ⟨_,_,_,_,_,l,u⟩ := layers.split
  obtain ⟨_,_,lo,_⟩ := l.rows
  obtain ⟨_,_,hi,_⟩ := u.rows
  exact ⟨fun e eq => lo.symm ▸ win.low.correct pr ok e eq _ _,
    fun e eq => hi.symm ▸ win.high.correct pr ok e eq _ _,win.points pr⟩

def work (n k : ℕ) := 28*n+(treeRate+78)*(1+k)+350

theorem build_runs (pr : Projection x I J p) (body : Assembled x h) (inc : HeapSub h s.heap)
    (input : Input I p x d s g n)
    (ord : ((x.lane d).map (Payload.key r)).Pairwise (· < ·))
    (rad : s.reg 37 = .scalar r) (old : ChainAt f s.heap (s.reg 0) ss) :
    ∃ t m, ∃ z : SiteData, (build d).Runs s t
      (work (n-m) z.inner.length) (s.size+2*z.inner.length+7) ∧
      ChainAt f t.heap (t.reg 0) (z::ss) ∧ Added I x d g s.heap t.heap ss z r ∧
      t.reg 37 = .scalar r ∧ Tracks p x d (t.reg 35) (t.reg 36) (g.lo.evalX p) m ∧ m ≤ n := by
  obtain ⟨u,a,b,vs,m,one,dec,ready_⟩ := prepare_runs pr body inc input
  obtain ⟨t,z,two,chain,eq,side,ins,save,cursors⟩ := dispatch_runs ready_ ord rad old
  subst vs
  obtain ⟨l,w,win⟩ := ready_.window
  exact ⟨t,m,z,(Routine.seq_runs 8 one two).mono (by unfold work;omega) (by omega),
    chain,⟨side,a,b,l,w,win,ins⟩,save,cursors,dec⟩

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
