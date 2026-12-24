module
public import DCH.Unified.Merger.TwoPhaseEngine.CellAdvance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
open Archive
open SplitterFast (fastSplitter)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g : Heap} {w : Word}
  {n k limit : ℕ}

open MergerCharges
variable {P : Context S T H} {base : Heap} {j : Job S T H}
  {js : List (Job S T H)} {done : List SiteData} {fuel : ℕ}

private theorem ray_bill {m : ℕ} (h : m ≤ fuel) :
    k + 79 + rayCost m + 2 + C_slice * (fuel-m) ≤ k + fixedCost + C_slice * fuel := by
  have eq := congrArg (C_slice * ·) (Nat.add_sub_of_le h)
  simp only [fixedCost,rayCost,Nat.mul_add] at eq ⊢
  omega

theorem Stable.advance (ok : Stable W x sd τ base limit P)
    (pre : P s (j::js) done fuel) (a : Scratch) :
    Advance W τ P limit s a (j::js) done fuel := by
  obtain ⟨roof,above⟩ := ok.strict pre _ List.mem_cons_self
  obtain ⟨cap,⟨q⟩,w,g,n,src⟩ := ok.ready pre
  obtain ⟨t,k,sites,go,pay,ans⟩ := src.dispatch q
  rcases ans with ⟨y,stop,rfl,parked,hit⟩|⟨i,l,r,free,fork,rfl,ne,_⟩
  · have step := src.enter (close_body a go hit)
    refine ⟨t,a,js,y::done,fuel,_,k,ok.pause pre src go parked,?_,step.mono le_rfl cap,?_,
      bill_step pay ?_,?_,rebuild_pause stop src parked ⟨roof,above⟩⟩
    · simp only [probes,List.map_cons,List.sum_cons,Job.budget,probeBudget];omega
    · intro i hi
      have ne : i ≠ arg 3 := fun e => (by decide : ¬10 ≤ (arg 3).val) (e ▸ hi)
      rw [parked.1,Function.update_of_ne ne,Phase.ready_fixed _ _ _ hi]
    · simp [reserve,archiveReserve];omega
    unfold fixedCost;omega
  obtain ⟨c,fits,dec⟩ := fork.resolve src free W roof above
  obtain ⟨m,bound,_,_,aim,preserve⟩ := ok.route pre src go fork free fits
  obtain ⟨v,b,fire,reg,out,guards,wl,wr⟩ := fork.fire a aim
  obtain ⟨y,z,_,_,hi,lo,yl,zr,more⟩ := preserve v a b reg fire out guards wl wr
  obtain ⟨u,swap,pos,keep,link,tail⟩ := fork.exchange_runs reg out
  have good := more u swap pos keep link tail
  have step := src.enter (split_body a b go ne fire swap)
  refine ⟨u,b,_,_,_,_,k,good,?_,step.mono le_rfl cap,?_,bill_step pay ?_,
    ray_bill bound,rebuild_split free fits ⟨src.ord,roof,above⟩⟩
  · simp only [probes,List.map_cons,List.sum_cons]
    change probeBudget S c.origin.1 j.d.point.1 + (probeBudget S j.a.point.1 c.origin.1 + _) < _
    omega
  · obtain ⟨_,pop,held,_⟩ := fork
    intro i hi
    have same : saved v = saved t := by funext j;exact congrFun reg (slot j)
    rw [keep,same,held,pop,Phase.ready_fixed _ _ _ hi]
  simp only [reserve,archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    westJob,eastJob,yl,zr]
  omega

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
