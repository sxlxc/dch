module
public import DCH.Unified.Merger.PhysMergerStep.Alignment
public import DCH.Unified.Merger.PhysMergerStep.Routing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Opening SideQueue CutList RetireQueue SearchBounds
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

variable {τ : Params} {view : SpliceView}

theorem matched_vertex {S T : Finset Point} {H : Finset Shortcut}
    {d : Bool} {z : BoundRec} {e : SiteEnd S T H} (matchAt : z.matches τ d e) :
    z.vertex.eval τ ∈ S := by
  cases e with
  | selected c => rw [matchAt.2.1];exact upperVertices_subset _ c.rays.vertex
  | equality e =>
    rw [matchAt.2.1]
    split
    · exact upperVertices_subset _ e.edge.1
    exact upperVertices_subset _ e.edge.2.1

theorem reverse_descriptor {S V : Finset Point} {H L : Finset Shortcut}
    {bands : List (SiteBand S V H)} {rows : List (Bool × SiteData)}
    (al : List.Forall₂ (HistoricalRow τ view L) bands rows) :
    ∀ z ∈ stream true rows, z.lo.kind = .equality ∧ z.hi.kind = .equality ∧ z.inner = [] ∧
      (z.lo.vertex.eval τ = view.old ∨ z.hi.vertex.eval τ = view.old) := by
  induction al with
  | nil => simp [stream]
  | @cons a y _ _ h _ ih =>
    rcases y with ⟨_|_,w⟩
    · exact ih
    intro z hz
    rcases List.mem_cons.mp (show z ∈ w :: _ from hz) with rfl|tail
    · cases a with
      | ordinary o => cases o <;> contradiction
      | reversed e f =>
        cases e <;> cases f <;> simp only [HistoricalRow] at h
        obtain ⟨i,j,_,_,span,l,r,nil⟩ := h
        exact ⟨l.1,r.1,nil,span.pivot.imp (fun eq => l.2.1.trans eq)
          (fun eq => r.2.1.trans eq)⟩
    exact ih z tail

theorem stale_exterior (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v q)
    (g : History.GuardAt τ I J K G b x a lo hi view)
    (visible : view.old ∈ upperVertices (((painted τ J G).side (!b)).toFinset ∪
      ((painted τ I K).side b).toFinset : Finset Point))
    (rev : 0 < History.reverseCount g.faces.part.live.bands) :
    ∃ z ∈ data.archive b, z.owner = none ∧ z.inner = [] ∧
      (z.lo.vertex.eval τ = view.old ∨ z.hi.vertex.eval τ = view.old) ∧
      ∀ (S : Finset Point) (L : Finset Shortcut)
        (i j : SiteEnd ((painted τ J G).side b).toFinset S L),
        ¬ (z.lo.matches τ false i ∧ z.hi.matches τ true j) := by
  obtain ⟨rows,al,_,_,_,⟨pre,post,eq⟩,len⟩ := historical_rows g visible
  rw [←len] at rev
  obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos rev)
  have plain : z ∈ History.plain x b := by rw [eq];simp [mz]
  obtain ⟨l,h,nil,bad⟩ := reverse_descriptor al z mz
  have owner := (List.mem_filter.mp plain).2
  refine ⟨z,equality_exterior out plain l h,by simpa using owner,nil,bad,?_⟩
  rintro S L i j ⟨low,high⟩
  apply SpliceView.Valid.past_absent g.facts.valid
  exact bad.elim (fun e => e ▸ matched_vertex low) (fun e => e ▸ matched_vertex high)

theorem scanned_alignment (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
    (cert : Certificate τ (painted τ I K) x)
    (g : History.GuardAt τ I J K G b x a lo hi view)
    (al : List.Forall₂ (OpenBand τ ((painted τ J G).side b).toFinset)
      g.faces.part.live.bands ys) : History.reverseCount g.faces.part.live.bands = 0 :=
  reverse_requires_payload g.faces.part.live al (scanned_below out cert g)

end DCH.Unified.Merger.PhysMergerStep
