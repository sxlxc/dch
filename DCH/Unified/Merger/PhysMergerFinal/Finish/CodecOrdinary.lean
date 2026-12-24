module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDamage
import Mathlib.Tactic

/-! A deeply covered pivot cannot be a selected origin or the edge endpoint of any equality descriptor. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open Historical
variable {V : Finset Point} {H L : Finset Shortcut} {view : SpliceView}
  {l₀ r₀ : Point} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData}

private theorem matched {α : Type} {R : α → SiteData → Prop} {xs : List α}
    (rel : List.Forall₂ R xs ss) (mem : z₀ ∈ ss) : ∃ y, R y z₀ := by
  induction rel with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,h⟩
    exact ih m

theorem avoid_inner (w : History.Guarded τ S V T H L ss us view l₀ r₀ own)
    (m : z₀ ∈ us) (k : Shortcut) (mk : k ∈ H)
    (lower : k.height l₀.1 < l₀.2) (higher : k.height r₀.1 < r₀.2)
    (high : k.height view.old.1 < view.old.2) :
    z₀.lo.vertex.eval τ ≠ view.old ∧ z₀.hi.vertex.eval τ ≠ view.old := by
  obtain ⟨row,match_⟩ := matched w.pair.opposite m
  have below : view.old ∉ upperClosure S := by
    intro bad
    have clash := w.facts.cuts _ mk _ bad _ w.facts.valid.old_vertex.1 rfl high.le
    exact high.not_ge (clash.elim (fun lt => lt.le) And.left)
  have meet (e : EdgeEquality V S L) : e.point ∈ upperClosure S := by
    obtain ⟨z,_,eq⟩ := reverse_index w e
    rw [←eq];exact z.inner
  have avoid {d : Bool} {a : SiteEnd V S L} {b : BoundRec}
      (atEnd : b.matches τ d a) : b.vertex.eval τ ≠ view.old := by
    intro eq
    cases a with
    | selected c =>
      have mem := (interior_subset c.inside).1
      have same : c.origin = view.old := atEnd.2.1.symm.trans eq
      exact below (same ▸ mem)
    | equality e =>
      cases d
      · exact no_meet (w.facts.cuts _ mk) lower high
          (w.facts.valid.old_left_link w.facts.west) e (meet e) (.inr (eq.symm.trans atEnd.2.1))
      exact no_meet (w.facts.cuts _ mk) high higher
        (w.facts.valid.old_right_link w.facts.east) e (meet e) (.inl (eq.symm.trans atEnd.2.1))
  exact ⟨avoid match_.low,avoid match_.high⟩

theorem Inside.ordinary (w : Inside root I J K G u b flip p pkt h g x a lo hi)
    (site : z₀ ∈ x.archive d) (plain : z₀.owner = none) (m : z₀ ∈ History.plain x d) :
    z₀.lo.vertex ≠ a.pivot ∧ z₀.hi.vertex ≠ a.pivot ∧ a.pivot ∉ z₀.inner := by
  obtain ⟨_,_,_,rows,_,_,post⟩ := w.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨τ,⟨view,key,_,win,_,_⟩,cert⟩ := (post.witness.and post.logical.cert).exists
  have pivot : view.old = a.pivot.eval τ := by
    rw [key,Loc.eval,post.point w.call,TieBookWrapper.winner,Function.comp_apply,Tie.key,w.call.pivot.2.1]
    cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
  by_cases side : d = b
  · subst d
    obtain ⟨pre,tail,lane,_⟩ := w.plan.current
    have mp : a.pivot ∈ x.lane b := by simp [lane]
    obtain ⟨i,owner⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr w.buried.marked)
    have old := live.graph.shortcut _ (inAll mp) i owner
    rw [lane_side live.graph mp] at old
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp old
    have dir := cert.directions b
    obtain ⟨line,ev,mk⟩ := cut_eval dir mc
    have high {v : Loc} (mv : v ∈ x.lane b) (link : v.shortcut = some c.addr) :
        line.height (v.eval τ).1 < (v.eval τ).2 := by
      obtain ⟨_,eq,lt⟩ := (dir.owners _ mv _ mc).mp link
      obtain rfl := Option.some.inj (eq.symm.trans ev)
      exact lt
    have hit := avoid_inner win m line mk
      (high (v:=lo) (by simp [lane]) (w.buried.left.trans owner))
      (high (v:=hi) (by simp [lane]) (w.buried.right.trans owner))
      (by rw [pivot];exact high mp owner)
    rw [pivot] at hit
    refine ⟨fun e => hit.1 (congrArg (Loc.eval τ) e),fun e => hit.2 (congrArg (Loc.eval τ) e),?_⟩
    by_cases outside_ : z₀.addr ∈ ids rows
    · obtain ⟨z,mz,eq⟩ := List.mem_map.mp outside_
      have same : z = z₀ := by
        have nd := ArchivePath.unique live.graph
        rw [both_eq] at nd
        exact List.inj_on_of_nodup_map nd (post.plain z mz).1
          (by cases b <;> simp [Data.both,site]) eq
      subst z
      obtain ⟨⟨flag,t⟩,mt,rfl⟩ := List.mem_map.mp mz
      have sign : flag = true := (post.known _ mt).2.trans
        (by simp;exact (cert.directions b).polarity _ site)
      subst flag
      rw [post.reverse _ mt];simp
    exact (post.clean _ _ site plain ((Extract.exterior ..).mpr
      ⟨List.mem_map_of_mem site,outside_⟩)).2.2
  have diff : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
  have safe := forward_safe win (diff ▸ m)
  rw [pivot] at safe
  exact ⟨fun e => safe.1 (congrArg (Loc.eval τ) e),
    fun e => safe.2.1 (congrArg (Loc.eval τ) e),fun n => safe.2.2 (List.mem_map_of_mem n)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
