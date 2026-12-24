module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTick
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseFollowing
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

theorem Relabeled.spine (lab : Relabeled src x) :
    SpineCore.spine x = (SpineCore.spine src).map (Incident.site lab.tags) := by
  have go (n : ℕ) (us vs : List SiteData) :
      interleave n (us.map (Incident.site lab.tags)) (vs.map (Incident.site lab.tags)) =
      (interleave n us vs).map (Incident.site lab.tags) := by
    induction n generalizing us vs with
    | zero => rfl
    | succ n ih =>
      cases us with
      | nil => rfl
      | cons z zs =>
        simp only [List.map_cons,interleave]
        change _ :: (if z.hi.kind = .equality then _ else _) = _ :: _
        split <;> rw [ih]
  rw [SpineCore.spine,SpineCore.spine,lab.both,List.length_map,lab.plain,lab.plain,go]

def OnSpine (x : Data) (j : Job) :=
  (∃ z ∈ spine x, j = Fuse.inside z) ∨
  ∃ ps z y qs, spine x = ps ++ z::y::qs ∧ z.hi.kind = .established ∧
    y.polarity = z.polarity ∧ j = across z y

theorem on_spine (ov : SpineOverlay x h g) (eq : spine x = ps ++ ss ++ qs)
    (mem : j ∈ jobs ss) : OnSpine x j := by
  induction ss generalizing ps with
  | nil => contradiction
  | cons z ss ih =>
    rw [jobs] at mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact .inl ⟨z,by simp [eq],rfl⟩
    rcases List.mem_append.mp m with extra|m
    · cases ss with
      | nil => contradiction
      | cons y ys =>
        rw [Fuse.extra] at extra
        split at extra
        next est =>
          have adj : spine x = ps ++ z::y::(ys ++ qs) := by
            rw [eq,List.append_assoc];rfl
          exact .inr ⟨_,_,_,_,adj,est,consecutive ov adj est,List.mem_singleton.mp extra⟩
        contradiction
    exact ih (ps:=ps ++ [z]) (by simp [eq,List.append_assoc]) m

theorem less (l r : Loc) :
    ∀ᶠ τ in levels, CertRefine.PerturbBridge.cmp l.point r.point = .lt ↔
      (l.eval τ).1 < (r.eval τ).1 := by
  filter_upwards [decidePred_sound polyCmpX ![l.point,r.point]] with t sign
  rw [eval_polyCmpX] at sign
  change decidePred polyCmpX ![l.point,r.point] = .lt ↔ _
  rw [(MergerInit.signs sign).1]
  simp [Loc.eval]

theorem ordered_row {tab : CandidateTable S} {p q : SiteEnd S T H}
    (s : Sites tab p q) {r : Exchange.Record tab T H} (m : r ∈ Exchange.inside s) :
    r.lo.Ordered r.hi := by
  induction s with
  | done => contradiction
  | step cell _ ih =>
    cases cell with
    | reverse => exact ih m
    | forward _ _ a =>
      rcases List.mem_cons.mp m with rfl|m
      · exact a.valid.2.1
      exact ih m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
