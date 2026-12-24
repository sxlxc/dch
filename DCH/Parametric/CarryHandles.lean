module

public import DCH.Parametric.PublishedHandles
import Mathlib.Tactic

/-! Propagate uniqueness of newly written handles through the seed and every promotion, including blocks consumed again in the same update. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {V : Type} {E : ℕ→ℕ}

theorem CarryStages.fresh {σ rep j} {vs ws : List (View (rankBudget j))} {births : List (Birth (σ:=σ) rep)} {zs}
    (moves : CarryStages vs births zs ws) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (big : 256≤j) (pool : Finset ℕ) (inj : Set.InjOn point pool)
    (stage : Stage (degree j) hp point tag s pool (payloads vs)) (sep : separate vs)
    (ad : Admits point tag pool vs) :
    FreshTrace hp point tag j s (zs.map (Promotion.call tag)) := by
  induction moves generalizing s with
  | stop => trivial
  | @join birth z bs zs ws old frame fresh live same selected output rank previous issued tail ih =>
    let a := z.call tag
    let out := (a.exec hp point tag j s).ret
    have receipt := promotion_receipt tag z old fresh previous issued
    have newSep := merged_separate old frame fresh sep same
    have newAd := merged_admits old frame fresh ad same
    have yes := exchange_fresh frame old [fresh] stage newSep newAd.inverse
    have after_ : Stage (degree j) hp point tag out pool (payloads (fresh::frame)) := by
      change Stage (degree j) hp point tag ((z.call tag).exec hp point tag j s).ret pool _
      rw [receipt]; exact stage_exchange (epoch_parameters big).1 hp point tag s pool inj frame old [fresh] stage sep newSep ad newAd
    have rest := ih out after_ newSep newAd
    exact ⟨by rw [receipt]; exact yes,rest⟩

theorem insert_fresh {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Dynamic hs A hp point tag j)
    (p : Point) (big : 256≤j) (room : s.outer.epoch.count+1≤2^(j+1)) (fresh : p ∉ s.outer.epoch.lines)
    (tk : point (tag p)=p) :
    let z := s.outer.add p big room fresh
    FreshTrace hp point tag j s.index (z.data.calls tag) := by
  let f := s.outer
  let z := f.add p big room fresh
  let vs := f.store.views f.valid
  let T := Insert.insert p f.epoch.lines
  let pool := T.image tag
  obtain ⟨seed,line,born,moves⟩ := add_stages f p big room fresh
  change seed.lines={p} at line; change z.data.singleton.born=sequence seed.tree at born
  have cover : covered vs=f.epoch.lines := frame_covered f
  have newCover : covered (seed::vs)=T := by
    ext a; simp [T,mem_covered,List.mem_cons,line,or_and_right,exists_or,←cover]
  have decode (q) (m : q ∈ T) : point (tag q)=q := (Finset.mem_insert.mp m).elim (fun e => e ▸ tk) (s.tickets _)
  have inj := Dynamic.ticket_inj decode
  have sep : separate (seed::vs) := by
    apply List.pairwise_cons.mpr; refine ⟨?_,frame_separate f⟩
    intro r m; rw [line,Finset.disjoint_singleton_left]
    exact fun inside => fresh (cover ▸ mem_covered.mpr ⟨r,m,inside⟩)
  have ad : Admits point tag pool (seed::vs) := by
    intro r mr p' m
    have h : p' ∈ T := newCover ▸ mem_covered.mpr ⟨r,mr,m⟩
    exact ⟨decode _ h,Finset.mem_image_of_mem tag h⟩
  have init := s.staged.enlarge (Finset.image_mono tag (Finset.subset_insert p f.epoch.lines))
  have preAd : Admits point tag pool vs := ad.part (fun _ m => List.mem_cons_of_mem _ m)
  have first := exchange_fresh vs [] [seed] init sep ad.inverse
  have staged := stage_exchange (epoch_parameters big).1 hp point tag s.index pool inj vs [] [seed] init (frame_separate f) sep preAd ad
  let a : SecondaryCall := .publish [] (reports none none z.data.singleton.born)
  have call : a=.publish (reportHandles tag (payloads ([] : List (View (rankBudget j))))) (payloads [seed]) := by
    rw [show a=.publish [] (reports none none z.data.singleton.born) from rfl,born]
    simp [payloads,reportHandles,View.payloads]
  change FreshWrites tag s.index a ∧ _
  refine ⟨by rw [call]; exact first,?_⟩
  apply moves.fresh hp point tag (a.exec hp point tag j s.index).ret big pool inj
  · rw [call]; exact staged
  · exact sep
  · exact ad

end DCH.Parametric.Outer.Catalog
