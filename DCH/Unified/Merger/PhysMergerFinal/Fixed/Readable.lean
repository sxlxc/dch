module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Oriented
public import DCH.Unified.Merger.PhysMergerFinal.InnerRows
import Mathlib.Tactic

/-! Current cache visibility for stationary splitter probes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value low high : Word}

variable {y : SiteData}

namespace Fixed
open Launch (oldInner oldOuter edited family)
open DisjointCoreCreate.Anchors
open CutList

variable {line : Line} {a d : Loc} {τ : Params}

open Refine (ReadBound Ends cache_tag known_pair Wall)
variable {g : Heap} {bound : BoundRec}

theorem ends (mem : z ∈ stream false w.hist) (kind : (boundary z east).kind = .established)
    (stored : line ∈ (boundary z east).line) : Ends w.ext line := by
  obtain ⟨τ,input,_,_,_,_,_,order,_⟩ := w.ordered.exists
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  have source := w.line_sources mem (l:=line)
    (by cases east; exact .inl stored;exact .inr stored)
  have matched : (boundary z east).matches τ east (if east then j else i) := by
    cases east
    · exact lo
    exact hi
  cases eq : (if east then j else i) with
  | equality =>
    rw [eq] at matched
    exact Kind.noConfusion (kind.symm.trans matched.1)
  | selected c =>
    rw [eq] at matched
    obtain ⟨_,_,l,ml,adj,_⟩ := matched
    obtain rfl := Option.some.inj ((show (boundary z east).line = some l from ml).symm.trans stored)
    have cache (v : Loc) (mv : v ∈ w.x.all) (here : v.eval τ ∈ upperVertices (oldInner w τ)) :
        Access.Cache w.ext v := by
      apply front_cache w.post (fun _ _ rd => rd) (!b) v
      rw [w.post.model.other]
      have off : v ∉ w.x.lane b := by
        intro bad
        have hit := List.mem_map_of_mem (f:=Loc.eval τ) bad
        rw [show (w.x.lane b).map (Loc.eval τ) = _ from (input.cert.directions b).source] at hit
        exact Finset.disjoint_left.mp input.fr.oldDis (upperVertices_subset _ here)
          (List.mem_toFinset.mpr hit)
      cases b <;> simp only [Data.all,List.mem_append,Bool.not_false,Bool.not_true] at mv off ⊢ <;> tauto
    exact ⟨cache _ source.1 adj.1,cache _ source.2 adj.2.1⟩

theorem visible (w : Work root I J K G u b flip p xs h f s out)
    (lines : ∀ l ∈ bound.line, g.lookup l.addr = some (lineRow l))
    (live : bound.kind = .established →
      ∀ l ∈ bound.line, Ends w.ext l ∧ Pairs w l ∧ l.hitA ≠ none ∧
        (l.hitB = none → ∀ a ∈ l.hitA, Access.Known w.ext a)) :
    ReadBound w.data (!b) w.ext g bound := by
  have pin := front_pinned w.post (fun _ _ rd => rd) b
  refine ⟨lines,?_,?_,?_⟩
  · intro kind l m
    obtain ⟨⟨a,d⟩,pair,one,wall⟩ := live kind l m
    refine ⟨cache_tag a,cache_tag d,?_,?_⟩
    · intro v mv
      cases e : l.hitB with
      | none => exact wall e v mv
      | some y => exact (known_pair pin (pair _ mv y e)).1
    obtain ⟨u,mu⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr one)
    exact fun _ n => (known_pair pin (pair u mu _ n)).2
  · intro l m
    unfold facingLine at m
    split at m
    next kind => exact (live kind _ m).1
    contradiction
  intro kind l m
  rw [Bool.not_not]
  exact (live kind _ m).2.1

theorem readable (mem : z ∈ stream false w.hist)
    (edit : PerturbedEdit I K b p xs J G flip)
    (wall : (boundary z east).kind = .established → Wall w.ext (boundary z east)) :
    ∀ᶠ τ in levels, ∀ (d : BoundRec) (g : Heap),
      Revision w east (boundary z east) d →
      (∀ l ∈ d.line, g.lookup l.addr = some (lineRow l)) →
      ∀ i : SiteEnd (oldInner w τ) (edited w τ) (family w τ),
        d.matches τ east i → ReadBound w.data (!b) w.ext g d := by
  by_cases exists_ : (boundary z east).kind = .established ∧
      ∃ line, line ∈ (boundary z east).line
  · obtain ⟨kind,orig,mo⟩ := exists_
    filter_upwards [retained_pairs mem edit kind mo] with τ kept
    intro d g revision lines i matched
    apply visible w lines
    intro now l m
    obtain ⟨_,old,stored,action⟩ := revision now
    obtain rfl := Option.some.inj ((show (boundary z east).line = some old from stored).symm.trans mo)
    have cache := ends mem kind stored
    rcases action with ⟨same,no⟩|⟨a,b,seq,changed⟩
    · obtain rfl := Option.some.inj (same.symm.trans m)
      cases i with
      | equality => exact Kind.noConfusion (now.symm.trans matched.1)
      | selected q =>
        obtain ⟨_,_,other,mother,edge,org,hit⟩ := matched
        obtain rfl := Option.some.inj (same.symm.trans mother)
        have at_ : (endpoint east old.a old.b).eval τ = q.origin := by
          cases east <;> exact org
        have pos : old.hitA ≠ none := by
          obtain ⟨v,mv,_⟩ := hit
          rw [show old.hitA = some v from mv]
          simp
        exact ⟨cache,kept no q edge at_ hit,pos,wall kind _ stored⟩
    obtain rfl := Option.some.inj (changed.symm.trans m)
    exact ⟨cache,by simpa [Pairs,DisjointCoreTwoPhase.Scan.record] using current_pair w seq,
      by simp [DisjointCoreTwoPhase.Scan.record],by simp [DisjointCoreTwoPhase.Scan.record]⟩
  filter_upwards with τ
  intro d g revision lines _ _
  apply visible w lines
  intro now
  obtain ⟨kind,l,m,_⟩ := revision now
  exact (exists_ ⟨kind,l,m⟩).elim

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
