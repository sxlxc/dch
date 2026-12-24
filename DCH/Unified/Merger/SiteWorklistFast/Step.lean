module
public import DCH.Unified.Merger.SiteWorklistFast.Rules
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

variable {base f g : Rows 10} {x : Site} {s : Memory} {xs ys : List Site}
    {valid : Site → Prop} {c : ProtectedColoring x.inner.length} {z : ℕ}

theorem commit_runs (rules : Rules base valid) (ok : valid x)
    (ctx : Context (view s) x.cell)
    (out : FastWorklistRep base ((view s).reg 34) ys g)
    (tail : FastWorklistRep g x.cell.nextSite xs f) (ready : Ready base x c)
    (reply : SplitterFast.Answer fastSplitter.closed x.inner c (low (view s)) f z) :
    ∃ t, commit.Runs s t (projectCost+49) (s.size+2) ∧ Result base valid x xs ys t z := by
  rcases reply with ⟨flag,no,a,h,d,r⟩ | ⟨i,m,hit,idx,z',out',val⟩
  · have eq : s.reg (bank 29) = s.reg (bank 33) := flag.trans ctx.nil.symm
    obtain ⟨u,run,st⟩ := publish_runs ctx out tail h d r
    obtain ⟨t,go,e⟩ := embed_runs (s:=s) run
    have sz : (view s).size = s.size := rfl
    refine ⟨t,(ifEq_true eq go).mono (by omega) (by omega),⟨_,_,.pause (s:=view s) (z:=z) ready no,
      by simp,by simp [reserve,paused],?_⟩⟩
    rw [e];exact st
  obtain ⟨flag,piv,a,b,p,q,h,d,sep,l,r,fee⟩ := cut_of_output out' val
  obtain ⟨lo,hi,v,stored,kids⟩ := rules.hit x ok c ready i hit m idx
  have ne : s.reg (bank 29) ≠ s.reg (bank 33) := by
    change (low (view s)).reg 29 ≠ (view s).reg 33
    simp [flag,ctx.nil]
  have inc : Seed.Contains base s.heap := by
    intro j row lk
    change (low (view s)).heap.lookup j = _
    have more := tail.includes _ _ (out.includes _ _ lk)
    rw [h,Finmap.lookup_union_right (fun n => sep j n (Finmap.mem_of_lookup_eq_some more)),more]
  have dat : v.Stored s.heap ((view s).reg 3) := by
    rw [show (view s).reg 3 = _ from piv.2];exact stored.mono inc
  obtain ⟨u,go,pj⟩ := project_runs ctx.nil dat
  obtain ⟨y,j,run,st⟩ := fork_runs (i:=i) ctx pj out tail h d sep l r
  obtain ⟨t,fin,e⟩ := embed_runs (s:=u) run
  have sz : (view u).size ≤ s.size := go.output_size
  have k := kids (view s) p q j
  refine ⟨t,(ifEq_false ne (Routine.seq_runs (bank 33) go fin)).mono le_rfl (by omega),
    ⟨_,_,.split (s:=view s) (p:=p) (q:=q) (j:=j) ready hit idx lo hi stored,
    by simp [k],?_,?_⟩⟩
  · rw [fee]
    simp [reserve,childL,childR]
  rw [e];exact st

theorem protectedStepRoutine_runs (rules : Rules base valid) (ok : valid x)
    (st : Stacks base (view s) (x::xs) ys) :
    ∃ t z work, protectedStepRoutine.Runs s t work (s.size+room x+2) ∧
      Result base valid x xs ys t z ∧ work + rate*z ≤ rate*x.phi + localFee x := by
  obtain ⟨nil,g,out,rep⟩ := st
  obtain ⟨u,a,f,run,ld,h,d,one,tail,n,o,sz⟩ := pop_runs rep
  obtain ⟨m,start,em⟩ := embed_runs (s:=s) run
  subst u
  obtain ⟨c,compatible,ready⟩ := rules.colors _ ok _ one
  have inc : Seed.Contains base f := fun j r lk => tail.includes _ _ (out.includes j r lk)
  obtain ⟨v,z,w,go,reply,keep,fee⟩ := query_runs (s:=m) ld (n.trans nil)
    compatible h d (ready.mono inc)
  have ctx := (Context.of_loaded ld (n.trans nil)).keep keep
  rw [ld.next] at tail
  have archive : FastWorklistRep base ((view v).reg 34) ys g := by
    rw [keep 34 (by decide),o];exact out
  obtain ⟨t,last,post⟩ := commit_runs rules ok ctx archive tail ready reply
  have sz₀ : (view s).size = s.size := rfl
  have sz₁ : f.keys.card ≤ s.size := by
    rw [sz₀,show (view m).size = (view m).heap.keys.card from rfl,h,rows_union_card d] at sz
    omega
  have sz₂ := go.output_size
  exact ⟨t,z,_,(Routine.seq_runs (bank 33) start (Routine.seq_runs (bank 33) go last)).mono
    le_rfl (by omega),post,by unfold localFee;omega⟩

end DCH.Unified.Merger.SiteWorklistFast
