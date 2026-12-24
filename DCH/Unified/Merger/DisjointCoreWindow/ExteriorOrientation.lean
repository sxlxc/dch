module
public import DCH.Unified.Merger.DisjointCoreWindow.ClipIndices
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open Scrubbing

/-- Replacing one locator preserves every edge whose endpoints avoid it. -/
theorem away_pair {p i j : Loc} (pre rest vs : List Loc)
    (left : i ≠ p) (right : j ≠ p)
    (old : ∃ l r, pre ++ p :: rest = l ++ i :: j :: r) :
    ∃ l r, pre ++ vs ++ rest = l ++ i :: j :: r := by
  obtain ⟨l,r,e⟩ := old
  induction pre generalizing l with
  | nil =>
    cases l with
    | nil => exact (left (List.cons.inj e).1.symm).elim
    | cons h l => exact ⟨vs ++ l,r,by simp [(List.cons.inj e).2]⟩
  | cons a pre ih =>
    cases l with
    | nil =>
      obtain ⟨eq,rem⟩ := List.cons.inj e
      cases pre with
      | nil => exact (right (List.cons.inj rem).1.symm).elim
      | cons h us =>
        exact ⟨[],us ++ vs ++ rest,by simp [eq,(List.cons.inj rem).1]⟩
    | cons h l =>
      obtain ⟨u,w,ok⟩ := ih l (List.cons.inj e).2
      exact ⟨a::u,w,by simp [ok]⟩

variable {x : Data} {b : Bool} {p : Loc} {t : Store R_win 10} {gone : Finset Cut}

def NoExterior (x : Data) (t : Store R_win 10) (b : Bool) (gone : Finset Cut) :=
  ∀ c ∈ gone, ∀ z ∈ exterior t (x.archive (!b)), ¬ (z.lo.hits c.edge ∨ z.hi.hits c.edge)

def exteriorData (x : Data) (t : Store R_win 10) (b : Bool)
    (lane : List Loc) (gone : Finset Cut) : Data :=
  {x with lane := fun d => if d = b then lane else x.lane d,
          archive := fun d => exterior t (x.archive d),
          cuts := fun d => (retainedCuts x b gone d).map (scrubCut t)}

theorem exterior_oriented (orient : OrientedHits x) (clear : FacingClear x b p t)
    (off : NoExterior x t b gone) {pre rest : List Loc} (vs : List Loc)
    (old : x.lane b = pre ++ p :: rest) :
    OrientedHits (exteriorData x t b (pre ++ vs ++ rest) gone) := by
  intro d z mz e me kind l ml i mi j mj
  change z ∈ exterior t (x.archive d) at mz
  rcases orient d z (List.mem_filter.mp mz).1 e me kind l ml i mi j mj with edge|⟨c,mc,h,k⟩
  · left
    refine ⟨rfl,?_⟩
    change ∃ u w, (if (!d) = b then _ else x.lane (!d)) = u ++ i :: j :: w
    split
    next eq =>
      subst b
      have diff := clear z (by simpa using mz) e me kind l ml i mi j mj
      exact away_pair pre rest vs diff.1 diff.2 (old ▸ edge.2)
    exact edge.2
  right
  refine ⟨scrubCut t c,List.mem_map_of_mem ?_,h,k⟩
  unfold retainedCuts
  split
  next eq =>
    subst b
    refine List.mem_filter.mpr ⟨mc,decide_eq_true fun m => ?_⟩
    apply off c m z (by simpa using mz)
    have hit : e.hits c.edge := ⟨kind,l,ml,i,mi,j,mj,h.symm,k.symm⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at me
    exact me.elim (fun eq => .inl (eq ▸ hit)) (fun eq => .inr (eq ▸ hit))
  exact mc


open DCH.JoinDelete.Physical (Directory)
open Filter

theorem no_exterior {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point}
    {u : Name} {flip : Bool} {pt : Point} {xs : List Point} {h f : Heap} {s v : Store R_win 10}
    {pkt : Word} {a : Anchors} {lo hi : Loc} {zs : List SiteData} {core saved g : Heap}
    (out : CleanSplice D r I K u cost b pt xs J G flip pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b pt xs J G flip)
    (q : Queued x r b flip a lo hi v s f zs) (frame : QueueFrame x r b flip a lo hi s core saved)
    (clip : Clipped r x b gone s t core g)
    (exact_ : ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset) :
    NoExterior x t b gone := by
  obtain ⟨τ,⟨view,tst,_⟩,eq⟩ := ((splice_geometry out edit).and exact_).exists
  obtain ⟨_,idx⟩ := frame.indices
  intro c mc z mz hit
  rw [eq] at mc
  have mem := List.mem_toFinset.mp (Finset.mem_filter.mp mc).1
  obtain ⟨_,_,empty,_⟩ := out.expired_cut tst.direction tst.old tst.valid mc
  obtain ⟨_,_,_,perm⟩ := idx.shortcut b c mem
  have sel := keep_selected (s:=t) (v:=s) (fun i _ => clip.regs i)
  have mz' : z ∈ exterior s (x.archive (!b)) := by simpa only [exterior,sel] using mz
  have inside := perm.mem_iff.mpr (mem_hitList.mpr ⟨z,mz',rfl,hit⟩)
  have same : omitSite s = omitSite v := by
    funext o;cases o <;> simp [omitSite,keep_selected q.keep]
  have e : scrubCut s c = scrubCut v c := by rw [scrubCut,scrubCut,omitHits,omitHits,same]
  rw [e,empty] at inside
  obtain ⟨w,mw,hw⟩ := List.mem_filterMap.mp inside
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mw
  contradiction

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
