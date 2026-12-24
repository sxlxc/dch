module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


open MarkerGap Exchange
variable {x dst : Data} {d : Bool} {js : List Fuse.Job} {j : Fuse.Job} {M : Finset Shortcut}


variable {y src old : Data} {J : Inputs} {I : Params → Inputs}

open SpineCore SpineCore.Init
variable {ps qs : List SiteData} {g h : Heap} {vs : List Loc} {a : Loc}

variable {b : Bool} {zz : SiteData} {w : ℝ}

variable {p q r : SiteEnd S T H} {tab : CandidateTable S} {s : Sites tab p q}
  {V : Finset Point} {ms : List SiteData}
  {hs : List (MarkerGap S T H)}

theorem choose_sublist {α β : Type} {R : α → β → Prop} {as cs : List α} {bs : List β}
    (all_ : List.Forall₂ R as bs) (sub : cs.Sublist as) :
    ∃ ds, List.Sublist ds bs ∧ List.Forall₂ R cs ds := by
  induction sub generalizing bs with
  | slnil => exact ⟨[],List.nil_sublist _,.nil⟩
  | cons _ _ ih =>
    cases all_ with
    | cons _ rest =>
      obtain ⟨ds,le,a⟩ := ih rest
      exact ⟨_,.cons _ le,a⟩
  | cons_cons _ _ ih =>
    cases all_ with
    | cons one rest =>
      obtain ⟨ds,le,a⟩ := ih rest
      exact ⟨_,.cons_cons _ le,.cons one a⟩

theorem DurableList.restrict {ls : List Job}
    (a : DurableList τ E js gs) (sub : ls.Sublist js) :
    ∃ hs, hs.Sublist gs ∧ DurableList τ E ls hs := by
  obtain ⟨ys,ys_,rfl⟩ := a
  obtain ⟨xs,le,xs_⟩ := choose_sublist ys_ sub
  exact ⟨_,le.flatMap MarkerSchedule.emit,_,xs_,rfl⟩

theorem jobs_sublist (ps ms qs : List SiteData) : (jobs ms).Sublist (jobs (ps ++ ms ++ qs)) := by
  induction ps with
  | cons z _ ih =>
    rw [List.cons_append,List.cons_append,jobs]
    exact .cons _ (List.Sublist.trans ih (List.sublist_append_right ..))
  | nil =>
    rw [List.nil_append]
    induction ms with
    | nil => exact List.nil_sublist _
    | cons z zs ih =>
      rw [List.cons_append,jobs,jobs]
      apply List.Sublist.cons_cons
      apply List.Sublist.append _ ih
      cases zs
      · exact List.nil_sublist _
      rw [List.cons_append]
      exact .refl _

theorem Covers.pending (a : Covers τ js gs) (mj : j ∈ js) (detail : Details τ j m)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (width : m.lo.1 < m.hi.1) :
    ∃ n ∈ gs, n.lo = m.lo ∧ n.hi = m.hi := by
  obtain ⟨xs,al,rfl⟩ := a
  induction al with
  | nil => contradiction
  | @cons i n is ns row _ ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp mj with rfl|mj
    · obtain ⟨l,r⟩ := row.1.same detail gp dis
      exact ⟨n,List.mem_append_left _ (by simp [MarkerSchedule.emit,l,r,width]),l,r⟩
    obtain ⟨u,mem,w⟩ := ih mj
    exact ⟨u,List.mem_append_right _ mem,w⟩

theorem Covers.contributed (a : Covers τ js gs) (mm : m ∈ gs) :
    ∃ j ∈ js, Details τ j m := by
  obtain ⟨xs,al,rfl⟩ := a
  induction al with
  | nil => contradiction
  | @cons i n is ns row _ ih =>
    rcases List.mem_append.mp (List.flatMap_cons .. ▸ mm) with yes|mm
    · have eq : m = n := by unfold MarkerSchedule.emit at yes;split at yes <;> simp_all
      exact ⟨_,List.mem_cons_self,eq.symm ▸ row.1⟩
    obtain ⟨j,mj,d⟩ := ih mm
    exact ⟨_,List.mem_cons_of_mem _ mj,d⟩

theorem DurableList.all_pair (a : History.Pair τ S T H K ss us) :
    DurableList τ a.archive.markerSet (jobs ss) a.archive.markerGaps := by
  have eq : coreGaps a.archive = a.archive.markerGaps := by
    suffices ∀ {tab : CandidateTable S} {p q : SiteEnd S T H} (s : Sites tab p q), q.own = [] →
        p.own ++ coreGaps s = s.markerGaps by
      simpa [SiteEnd.own] using this a.archive rfl
    intro tab p q s
    induction s with
    | done => simp [coreGaps,Sites.markerGaps]
    | @step a b c cell rest ih =>
      intro last
      rw [afterHead_step,Sites.markerGaps,List.append_assoc]
      cases rest with
      | done => simp only [afterHead,coreGaps,Sites.markerGaps,last,List.nil_append]
      | step =>
        rw [←ih last]
        rfl
  rw [←eq]
  exact durable_jobs _ (.pair a) (Finset.Subset.refl _) a.ordinary

theorem common_end (s : Sites tab p q)
    (fit : List.Forall₂ (History.Corresponds τ) (Exchange.inside s) ss)
    (mem : j ∈ jobs ss) (own : j.own = true) :
    ∃ c : PointCertificate S T H, j.west.matches τ true (.selected c) ∧
      j.east.matches τ false (.selected c) := by
  induction s generalizing ss with
  | done => cases fit;contradiction
  | @step i k l cell rest ih =>
    cases cell with
    | reverse => exact ih fit mem
    | forward =>
      cases fit with
      | @cons _ z _ zs head more =>
        rw [jobs] at mem
        rcases List.mem_cons.mp mem with rfl|m
        · contradiction
        rcases List.mem_append.mp m with m|m
        · cases zs with
          | nil => contradiction
          | cons y ys =>
            rw [extra] at m
            split at m
            next kind =>
              obtain rfl := List.mem_singleton.mp m
              cases k with
              | equality => exact Kind.noConfusion (kind.symm.trans head.high.1)
              | selected c =>
                cases rest with
                | done => cases more
                | step cell _ =>
                  cases cell with
                  | forward =>
                    cases more with
                    | cons start _ => exact ⟨c,head.high,start.low⟩
            contradiction
        exact ih more m

def Stayed (ss : List SiteData) (j : Job) :=
  ∃ z ∈ ss, j = Fuse.inside z ∨ (j.own = true ∧ (j.west = z.hi ∨ j.east = z.lo))

theorem from_sides (ps ms qs : List SiteData) (hit : j ∈ jobs (ps ++ ms ++ qs))
    (away : j ∉ jobs ms) : Stayed (ps ++ qs) j := by
  induction ps with
  | cons z ps ih =>
    rw [List.cons_append,List.cons_append,jobs] at hit
    rcases List.mem_cons.mp hit with rfl|hit
    · exact ⟨z,List.mem_cons_self,.inl rfl⟩
    rcases List.mem_append.mp hit with hit|hit
    · refine ⟨z,List.mem_cons_self,.inr ?_⟩
      generalize ps ++ ms ++ qs = xs at hit
      cases xs with
      | nil => contradiction
      | cons =>
        rw [extra] at hit
        split at hit
        · obtain rfl := List.mem_singleton.mp hit
          exact ⟨rfl,.inl rfl⟩
        contradiction
    obtain ⟨y,my,p⟩ := ih hit
    exact ⟨y,List.mem_cons_of_mem _ my,p⟩
  | nil =>
    rw [List.nil_append] at hit
    rw [List.nil_append]
    induction ms with
    | nil =>
      rw [List.nil_append] at hit
      clear away
      induction qs with
      | nil => contradiction
      | cons z qs ih =>
        rw [jobs] at hit
        rcases List.mem_cons.mp hit with rfl|hit
        · exact ⟨z,List.mem_cons_self,.inl rfl⟩
        rcases List.mem_append.mp hit with hit|hit
        · refine ⟨z,List.mem_cons_self,.inr ?_⟩
          cases qs
          · contradiction
          rw [extra] at hit
          split at hit
          · obtain rfl := List.mem_singleton.mp hit
            exact ⟨rfl,.inl rfl⟩
          contradiction
        obtain ⟨y,my,p⟩ := ih hit
        exact ⟨y,List.mem_cons_of_mem _ my,p⟩
    | cons z ms ih =>
      rw [List.cons_append,jobs] at hit
      rw [jobs,List.mem_cons,List.mem_append,not_or,not_or] at away
      rcases List.mem_append.mp ((List.mem_cons.mp hit).resolve_left away.1) with hit|hit
      · cases ms with
        | cons => exact (away.2.1 hit).elim
        | nil =>
          rw [List.nil_append] at hit
          cases qs with
          | nil => contradiction
          | cons y ys =>
            rw [extra] at hit
            split at hit
            · obtain rfl := List.mem_singleton.mp hit
              exact ⟨y,List.mem_cons_self,.inr ⟨rfl,.inr rfl⟩⟩
            contradiction
      exact ih away.2.2 hit

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
