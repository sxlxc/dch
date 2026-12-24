module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCoreGaps
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseJobs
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

open CreateShortcuts Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


variable {p q r : SiteEnd S T H} {tab : CandidateTable S} {s : Sites tab p q}

variable {j : Job} {w : SiteData}

def Covers (τ : Params) (js : List Job) (gs : List (MarkerGap S T H)) :=
  ∃ ms : List (MarkerGap S T H),
    List.Forall₂ (fun j m => Details τ j m ∧ m.lo.1 ≤ m.hi.1) js ms ∧
    ms.flatMap MarkerSchedule.emit = gs

theorem Covers.nil : Covers τ [] ([] : List (MarkerGap S T H)) := ⟨[],.nil,rfl⟩

theorem Covers.single (d : Details τ j m) (le : m.lo.1 ≤ m.hi.1) :
    Covers τ [j] (MarkerSchedule.emit m) :=
  ⟨[m],.cons ⟨d,le⟩ .nil,by simp⟩

private theorem append_proof {α β : Type} {P : α → β → Prop} {ps qs : List α} {ms ns : List β}
    (h : List.Forall₂ P ps ms) (k : List.Forall₂ P qs ns) :
    List.Forall₂ P (ps ++ qs) (ms ++ ns) := by
  induction h with
  | nil => exact k
  | cons head _ tail => exact .cons head tail

theorem Covers.append {ps qs : List Job} {ys : List (MarkerGap S T H)}
    (a : Covers τ ps gs) (b : Covers τ qs ys) : Covers τ (ps ++ qs) (gs ++ ys) := by
  obtain ⟨ms,h,rfl⟩ := a
  obtain ⟨ns,k,rfl⟩ := b
  exact ⟨ms ++ ns,append_proof h k,List.flatMap_append⟩

def Bracketed (s : Sites tab p q) :=
  ∀ u ∈ s.markerSet, ∃ a ∈ T, ∃ b ∈ T, a.1 < u.1 ∧ u.1 < b.1

theorem Bracketed.pair (pair : History.Pair τ S T H R ss us) : Bracketed pair.archive := by
  intro u mu
  exact ⟨_,upperVertices_subset _ pair.i.edge.1,_,upperVertices_subset _ pair.j.edge.2.1,
    marker_span pair mu⟩

theorem Bracketed.localPart (full : Bracketed s) {i k : SiteEnd S T H} (w : s.Local i k) :
    Bracketed w.live :=
  fun u m => full u (w.live_marks m)

theorem Bracketed.span (full : Bracketed s) {u v : Point}
    (mu : u ∈ s.markerSet) (mv : v ∈ s.markerSet) :
    ∃ a ∈ T, ∃ b ∈ T, a.1 < u.1 ∧ v.1 < b.1 := by
  obtain ⟨a,ma,_,_,l,_⟩ := full u mu
  obtain ⟨_,_,b,mb,_,r⟩ := full v mv
  exact ⟨a,ma,b,mb,l,r⟩

theorem Bracketed.tail {c : Historical.Cell tab p q} {rest : Sites tab q r}
    (full : Bracketed (Sites.step c rest)) : Bracketed rest := by
  intro u mu
  apply full
  obtain ⟨i,mi,hit⟩ := Finset.mem_biUnion.mp mu
  exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr
    (List.mem_cons_of_mem _ (List.mem_toFinset.mp mi)),hit⟩

def afterHead : {p q : SiteEnd S T H} → Sites tab p q → List (MarkerGap S T H)
  | _,_,.done _ => []
  | p,_,.step _ _ => p.own

theorem afterHead_step (c : Historical.Cell tab p q) (rest : Sites tab q r) :
    coreGaps (Sites.step c rest) = c.markerGaps ++ (afterHead rest ++ coreGaps rest) := by
  cases rest <;> rfl

theorem covers_extra (full : Bracketed s) (mark : w.hi.matches τ true p)
    (fit : List.Forall₂ (History.Corresponds τ) (Exchange.inside s) ss) :
    Covers τ (extra w ss) (afterHead s) := by
  cases s with
  | done => cases fit;exact Covers.nil
  | @step p q r cell rest =>
    change Covers τ _ p.own
    cases p with
    | equality e =>
      have no : w.hi.kind = .equality := mark.1
      cases ss <;> simpa [extra,no,SiteEnd.own] using
        (Covers.nil (S:=S) (T:=T) (H:=H) (τ:=τ))
    | selected c =>
      cases cell with
      | forward _ _ archive sound width =>
        cases fit with
        | @cons _ z _ _ start _ =>
          have yes : w.hi.kind = .established := mark.1
          rw [extra,ite_eq_left yes]
          let m : MarkerGap S T H := ⟨c.left,c.right,.point c⟩
          have place (u) (mu : u ∈ (SiteEnd.selected c).marks) :
              u ∈ (Sites.step (.forward _ _ archive sound width) rest).markerSet :=
            Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr List.mem_cons_self,mu⟩
          exact Covers.single (m:=m) ⟨⟨_,mark,rfl⟩,⟨_,start.low,rfl⟩,
            full.span (place _ (SiteEnd.selected c).exit_mem.1)
              (place _ (SiteEnd.selected c).exit_mem.2)⟩
            (c.origin_mem.1.trans c.origin_mem.2)

theorem covers_jobs (s : Sites tab p q) (full : Bracketed s)
    (fit : List.Forall₂ (History.Corresponds τ) (Exchange.inside s) ss) :
    Covers τ (jobs ss) (coreGaps s) := by
  induction s generalizing ss with
  | done => cases fit;exact Covers.nil
  | @step i j k cell rest ih =>
    have bounds := full.tail
    rw [afterHead_step]
    cases cell with
    | reverse =>
      have empty : afterHead rest = [] := by cases rest <;> rfl
      rw [empty,List.nil_append]
      exact ih bounds fit
    | forward _ _ a sound width =>
      cases fit with
      | @cons _ z _ _ first more =>
        let m : MarkerGap S T H := ⟨i.toRight,j.toLeft,sound.1.some⟩
        have details : Details τ (inside z) m :=
          ⟨⟨_,first.low,rfl⟩,⟨_,first.high,rfl⟩,full.span
            (Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr List.mem_cons_self,i.exit_mem.2⟩)
            (Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr
              (List.mem_cons_of_mem _ List.mem_cons_self),j.exit_mem.1⟩)⟩
        exact (Covers.single details (i.exits_ordered j a.valid.2.1)).append
          ((covers_extra bounds first.high more).append (ih bounds more))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
