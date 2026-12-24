module
public import DCH.Unified.Merger.TwoPhaseEngine.SaveOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


open WindowQueue SideQueue Opening

variable {S V : Finset Point} {H L : Finset Shortcut} {view : SpliceView}
  {rs hist : List (Bool × SiteData)} {bs : List (SiteBand S V H)}
  {g h : Heap} {zs : List SiteData}

theorem historical_ids (before : bs.Forall₂ (HistoricalRow τ view L) rs)
    (after : bs.Forall₂ (HistoricalRow τ view L) hist)
    (same : ∀ d, (stream d hist).map SiteData.addr = (stream d rs).map SiteData.addr) :
    (hist.map Prod.snd).map SiteData.addr = (rs.map Prod.snd).map SiteData.addr := by
  induction before generalizing hist with
  | nil => cases after;rfl
  | @cons a dz bs rs hd _ ih =>
    cases after with
    | @cons _ ey _ hist hy tail =>
      obtain ⟨d,z⟩ := dz
      obtain ⟨e,y⟩ := ey
      have eq : d = e := by
        cases a with
        | ordinary t => cases t <;> cases d <;> cases e <;> first | rfl | exact False.elim hd | exact False.elim hy
        | reversed p q =>
          cases p <;> cases q <;> cases d <;> cases e <;> first | rfl | exact False.elim hd | exact False.elim hy
      subst e
      have here := same d
      simp only [stream,List.filter_cons,beq_self_eq_true,ite_true,List.map_cons,
        List.cons.injEq] at here
      refine congrArg₂ List.cons here.1 (ih tail ?_)
      intro j
      by_cases ej : d = j
      · subst j;exact here.2
      simpa [stream,ej] using same j

def Available (h : Heap) (z : SiteData) :=
  ∃ p q l r w a b, h.lookup z.addr = some (siteRow z p q l r w) ∧
    h.lookup z.lo.addr = some (boundRow z.lo a) ∧ h.lookup z.hi.addr = some (boundRow z.hi b)

theorem work_available (work : Worklist h zs) : ∀ z ∈ zs, Available h z := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨⟨_,_,_,_,_,_,head,lo,hi⟩,tail⟩ := work
    intro y m
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨_,_,_,_,_,_,_,head,lo,hi⟩
    exact ih tail y n

theorem reverse_available (work : WindowQueue.Rows h zs) : ∀ z ∈ zs, Available h z := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨⟨_,_,head,lo,hi⟩,tail⟩ := work
    intro y m
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨_,_,_,_,_,_,_,head,lo,hi⟩
    exact ih tail y n

theorem restore_work (log : Linked h g (zs.map SiteData.addr))
    (ready : ∀ z ∈ zs, Available h z) : Worklist g zs := by
  have move (z) (m : z ∈ zs) : Available g z := by
    obtain ⟨p,q,l,r,_,a,b,rd,lo,hi⟩ := ready z m
    obtain ⟨w,lk⟩ := log.rows _ (List.mem_map_of_mem m) _ rd
    have fixed (u : BoundRec) (v : Word) (read : h.lookup u.addr = some (boundRow u v)) :
        g.lookup u.addr = some (boundRow u v) := by
      refine (log.away _ ?_).trans read
      intro hit
      obtain ⟨y,my,eq⟩ := List.mem_map.mp hit
      obtain ⟨_,_,_,_,_,_,_,head,_⟩ := ready y my
      rw [eq,read] at head
      have diff := congrFun (Option.some.inj head) 6
      change Word.nil = Word.scalar _ at diff
      contradiction
    refine ⟨p,q,l,r,w,a,b,lk.trans ?_,fixed _ _ lo,fixed _ _ hi⟩
    congr 1;funext j;fin_cases j <;> rfl
  have walk := log.chain
  clear log ready
  induction zs with
  | nil => exact .intro
  | cons z zs ih =>
    obtain ⟨_,_,_,_,w,_,_,head,bounds⟩ := move _ List.mem_cons_self
    obtain ⟨⟨_,lk,eq⟩,rest⟩ := walk
    obtain rfl := Option.some.inj (lk.symm.trans head)
    change w = front (zs.map SiteData.addr) at eq
    rw [eq] at head
    exact ⟨⟨_,_,_,_,_,_,head,bounds⟩,ih (fun _ m => move _ (.tail _ m)) rest⟩

end DCH.Unified.Merger.TwoPhaseEngine
