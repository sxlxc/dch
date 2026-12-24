module
public import DCH.Unified.Merger.SiteWorklistFast.Survivor
public import DCH.Unified.Merger.SiteWorklistFast.Query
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
open SiteWorklist.Inversion (fingers)
namespace Inversion

def requeue : Machine := branch 24 25 (embed (retain true))
  (branch 8 9 (embed (retain false)) (seq project (embed (forkStep.toRoutine 33))))

inductive Children (x : Site) (i : ℕ) (f : Rows 10) (m : Item) : List Site → Prop
  | first {u q} (end_ : i = 1) : Children x i f m [survivor x u true q]
  | last {u p} (end_ : i = x.inner.length) : Children x i f m [survivor x u false p]
  | middle {s p q j v} (lo : 1 < i) (hi : i < x.inner.length)
      (proj : Projection.Stored v f m.payload) :
      Children x i f m [childL x i v s p j,childR x i v s q]

variable {s : Memory} {x : Site} {base g f : Rows 10} {xs ys : List Site}
    {i z : ℕ} {m : Item}

theorem requeue_runs (ctx : Context (view s) x.cell)
    (out : FastWorklistRep base ((view s).reg 34) ys g)
    (tail : FastWorklistRep g x.cell.nextSite xs f)
    (rep : Cut (low (view s)) (x.inner.take i) (x.inner.drop (i-1)) m f z)
    (width : 2 ≤ x.inner.length) (lo : 1 ≤ i) (hi : i ≤ x.inner.length)
    (data : 1 < i → i < x.inner.length → ∃ v : Projection, v.Stored base m.payload) :
    ∃ t kids, requeue.Runs s t (projectCost+81) (s.size+2) ∧
      Children x i base m kids ∧ Stacks base (view t) (kids++xs) ys ∧ reserve kids ≤ z := by
  obtain ⟨_,pivot,a,b,p,q,h,d,sep,l,r,fee⟩ := rep
  have ll : s.reg (bank 24) = s.reg (bank 25) ↔ (x.inner.take i).length ≤ 1 :=
    fingers (s:=low (view s)) (b:=false) l
  have rr : s.reg (bank 8) = s.reg (bank 9) ↔ (x.inner.drop (i-1)).length ≤ 1 :=
    fingers (s:=low (view s)) (b:=true) r
  obtain ⟨af,bf⟩ := rows_disjoint_union_left.mp sep
  have h' := h.trans (rows_union_assoc ..)
  have d' := rows_disjoint_union_right.mpr ⟨d,af⟩
  have size : (view s).size = s.size := rfl
  by_cases left : (x.inner.take i).length ≤ 1
  · have e : i = 1 := by rw [List.length_take] at left;omega
    rw [show x.inner.drop (i-1) = x.inner by simp [e]] at r
    obtain ⟨u,v,run,st⟩ := retain_runs (b:=true) ctx out tail l left r h' d' bf
    obtain ⟨t,go,eq⟩ := embed_runs (s:=s) run
    refine ⟨t,_,(ifEq_true (ll.mpr left) go).mono (by omega) (by omega),
      .first (u:=v) (q:=q) e,by rw [eq];exact st,?_⟩
    simp [reserve,survivor,fee,e]
  by_cases right : (x.inner.drop (i-1)).length ≤ 1
  · have e : i = x.inner.length := by rw [List.length_drop] at right;omega
    rw [e,List.take_length] at l
    obtain ⟨heap,dis,_⟩ := Splitter.Full.flipHeap h' d' bf
    obtain ⟨u,v,run,st⟩ := retain_runs (b:=false) ctx out tail r right l heap dis af
    obtain ⟨t,go,eq⟩ := embed_runs (s:=s) run
    refine ⟨t,_,(ifEq_false (mt ll.mp left) (ifEq_true (rr.mpr right) go)).mono
      (by omega) (by omega),.last (u:=v) (p:=p) e,by rw [eq];exact st,?_⟩
    simp [reserve,survivor,fee,e]
  have lower : 1 < i := by rw [List.length_take] at left;omega
  have upper : i < x.inner.length := by rw [List.length_drop] at right;omega
  obtain ⟨v,stored⟩ := data lower upper
  have inc : Seed.Contains base s.heap := by
    intro j row lk
    change (low (view s)).heap.lookup j = _
    have more := tail.includes _ _ (out.includes _ _ lk)
    rw [h,Finmap.lookup_union_right (fun n => sep j n (Finmap.mem_of_lookup_eq_some more)),more]
  have dat : v.Stored s.heap ((view s).reg 3) := by
    rw [show (view s).reg 3 = _ from pivot.2];exact stored.mono inc
  obtain ⟨u,go,pj⟩ := project_runs ctx.nil dat
  obtain ⟨y,j,run,st⟩ := fork_runs (i:=i) ctx pj out tail h d sep l r
  obtain ⟨t,fin,e⟩ := embed_runs (s:=u) run
  have sz : (view u).size ≤ s.size := go.output_size
  refine ⟨t,_,(ifEq_false (mt ll.mp left) (ifEq_false (mt rr.mp right)
    (Routine.seq_runs (bank 33) go fin))).mono (by omega) (by omega),
    .middle (s:=view s) (p:=p) (q:=q) (j:=j) lower upper stored,by rw [e];exact st,?_⟩
  simp [reserve,childL,childR,fee]

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
