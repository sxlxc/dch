module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanDividers
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)
open GuardWindowBridge Schedule
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}


variable {pending : List SiteData} {later : List Event} {input : Triple}

def ScanFrame (base : Heap) (input : Triple) (js : List (Job S T H)) (done : List SiteData)
    (events : List Event) :=
  (∃ s a b bottom, input = packScan s a b ∧ Layout base s js [] bottom) ∧
    (∀ z ∈ done, Clean base z) ∧ Contact.Log base events

theorem stack_empty (w : Word) : stackHead [] w = w := by cases w <;> rfl

theorem ScanOutcome.reframe (res : ScanOutcome x sd τ base h s j js [] w g n q W loc start
    events bottom extra out after_ cost more pending later) (src : Source x sd τ s j w g n)
    (layout : Layout base s (j::js) [] bottom) (log : Contact.Log base events) :
    ∃ frame ids, Region frame base (ids ++ pending.flatMap SiteData.ids) ∧
      ids.length = 9 * ((later.length - events.length) / 2) ∧
      (∃ fresh batch, later = fresh ++ events ∧ ids = batch ++ fresh.flatMap eventRows ∧
        2 * batch.length = 5 * fresh.length ∧ (∀ item ∈ fresh, DividerAt h frame item)) ∧
      ScanFrame frame out more pending later := by
  cases res with
  | @paused a z scratch extra stop park lay cert =>
    obtain ⟨⟨_,sp,keys⟩,nd,clean,work,cur,zero,head,_⟩ := lay
    have live := Region.of_split sp keys nd
    simp only [footprint,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at live
    obtain ⟨frame,left,closed⟩ := live.partition
    have retired : Clean frame z := (clean z List.mem_cons_self).move (fun i m =>
      projected left _ ((closed.domain i).mpr (.inl m)))
    have active : Region a.heap frame (footprint js []) := by simpa [footprint] using left
    refine ⟨frame,[],by simpa using closed,by simp,⟨[],[],rfl,rfl,rfl,by simp⟩,⟨a,scratch,extra,saved a (arg 3),rfl,
      active.split,active.unique,by simp,work,cur,zero,(stack_empty _).symm,?_⟩,
      by simpa using retired,log.mono closed.keep⟩
    exact True.intro
  | @selected a i c z y scratch extra free fit lay effect fixed hi lo drop =>
    refine ⟨base,[],⟨by simp,by simp,by simp,fun _ _ rd => rd⟩,by simp,
      ⟨[],[],rfl,rfl,rfl,by simp⟩,⟨a,scratch,extra,bottom,rfl,lay⟩,by simp,log⟩
  | @inverted t lft rgt i l r ex u p d mid v a b y z z' aux last e f free fork hit
      hp same west east cut first second wr wl pl pr keep log' hd inc fixed cur batch work drop =>
    obtain ⟨frame,ids,len,grow,live⟩ := cut.newRows fork layout src.plain hp first second
      wr wl pl pr keep batch
    have lg := logged_frame live ids grow first second log batch.log
    have zero : saved last (arg 9) = .nil := by
      obtain ⟨_,_,_,_,push,_⟩ := batch.push
      rw [push.bank,Function.update_of_ne (by decide : arg 9 ≠ arg 3),fixed _ (by simp [StablePort])]
      exact (cut.registers fork).1
    let left := cutWest j e i free.real.2 (z.finish p.site true)
    let right := cutEast j f i free.real.2 (z'.finish d.site false)
    have active : Region last.heap frame (footprint (left::right::js) []) := by
      rw [footprint,List.append_nil]
      exact live
    refine ⟨frame,ids ++ eventRows b ++ eventRows a,by simpa using grow,?_,
      ⟨[b,a],ids,rfl,by simp,by simp [len],?_⟩,⟨last,lft.reg,rgt.reg,saved last (arg 3),rfl,active.split,active.unique,by simp,
        work.1,cur,zero,(stack_empty _).symm,?_⟩,by simp,lg⟩
    · simp [eventRows,len];omega
    · intro item m
      have rd := (cut.dividers fork layout hp first second wr wl item m).mono batch.frame
      apply rd.move
      apply projected live
      apply (grow.domain _).mpr
      left
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> simp [eventRows]
    exact True.intro

end DCH.Unified.Merger.TwoPhaseEngine.Refine
