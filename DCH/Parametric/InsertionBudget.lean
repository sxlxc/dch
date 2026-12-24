module

public import DCH.Parametric.AdditionStages
public import DCH.Parametric.ExchangeBudget
public import DCH.Parametric.CarrySpace
public import DCH.Parametric.SecondaryJournal
import Mathlib.Tactic

/-! All publications of a real insertion are eligible for the mixed
cost theorem, including the entering singleton and each intermediate
join which disappears again before the update returns. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {V : Type} {E : ℕ→ℕ}

theorem family_count {h} (vs : List (View h)) : (family vs).card≤vs.length :=
  (Finset.card_le_card (Finset.erase_subset ..)).trans ((List.toFinset_card_le _).trans_eq (List.length_map ..))

theorem promotion_receipt {h} (tag : Point→ℕ) (z : Promotion) (old : List (View h)) (fresh : View h)
    (pre : z.old=old.map (fun v : View h => ChainTree.sequence v.tree)) (post : z.issued.born=sequence fresh.tree) :
    z.call tag=.publish (reportHandles tag (payloads old)) (payloads [fresh]) := by
  unfold Promotion.call retiredHandles; rw [pre,List.flatMap_map,view_tickets,post]
  simp only [payloads,List.flatMap_cons,List.flatMap_nil,List.append_nil,View.payloads]

theorem CarryStages.legal {σ rep j} {vs ws : List (View (rankBudget j))} {births : List (Birth (σ:=σ) rep)} {zs}
    (moves : CarryStages vs births zs ws) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (big : 256≤j) (pool : Finset ℕ) (inj : Set.InjOn point pool) (exactPool : pool=(covered vs).image tag)
    (stage : Stage (degree j) hp point tag s pool (payloads vs)) (sep : separate vs)
    (bounds : vs.length≤blockCap j) (generic : PairSeparated (↑(covered vs) : Set Point)) (ad : Admits point tag pool vs) :
    SecondaryCall.LegalTrace hp point tag j s (zs.map (Promotion.call tag)) := by
  induction moves generalizing s with
  | stop => trivial
  | @join birth z bs zs ws old frame fresh live same selected output rank previous issued tail ih =>
    let a := z.call tag
    let out := (a.exec hp point tag j s).ret
    have receipt := promotion_receipt tag z old fresh previous issued
    have newCover := merged_covered old frame fresh same
    have newSep := merged_separate old frame fresh sep same
    have newAd := merged_admits old frame fresh ad same
    have smaller : (fresh::frame).length≤(old++frame).length := by
      have positive := List.length_pos_iff.mpr live
      simp only [List.length_cons,List.length_append]; omega
    have few := smaller.trans bounds
    have yes := exchange_legal hp point tag s frame old [fresh] pool stage (exactPool ▸ stage.scope) inj sep newSep generic
      ⟨(family_count _).trans bounds,(family_count _).trans few⟩ ad newAd
    have after_ : Stage (degree j) hp point tag out pool (payloads (fresh::frame)) := by
      change Stage (degree j) hp point tag ((z.call tag).exec hp point tag j s).ret pool _
      rw [receipt]; exact stage_exchange (epoch_parameters big).1 hp point tag s pool inj frame old [fresh] stage sep newSep ad newAd
    have rest := ih out (by rwa [newCover]) after_ newSep few (by rwa [newCover]) newAd
    exact ⟨by rw [receipt]; exact yes,rest⟩

theorem insert_legal {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Dynamic hs A hp point tag j)
    (p : Point) (big : 256≤j) (room : s.outer.epoch.count+1≤2^(j+1)) (fresh : p ∉ s.outer.epoch.lines)
    (tk : point (tag p)=p) (generic : PairSeparated (↑(Insert.insert p s.outer.epoch.lines) : Set Point)) :
    let z := s.outer.add p big room fresh
    SecondaryCall.LegalTrace hp point tag j s.index (z.data.calls tag) := by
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
  have size := epoch_spare big room
  have slots := f.epoch.valid.2.1.1
  rw [←slots,←List.length_flatten] at size
  have fewer : vs.length+1≤blockCap j := by change (f.epoch.head.ranks.flatten.map _).length+1≤_; rwa [List.length_map]
  have small : vs.length≤blockCap j := by omega
  have preGeneric : PairSeparated (↑(covered vs) : Set Point) := by
    rw [cover]
    intro a ma b mb ab c mc d md cd eq
    exact generic a (Finset.mem_insert_of_mem ma) b (Finset.mem_insert_of_mem mb) ab c (Finset.mem_insert_of_mem mc) d (Finset.mem_insert_of_mem md) cd eq
  have preAd : Admits point tag pool vs := ad.part (fun _ m => List.mem_cons_of_mem _ m)
  have first := exchange_legal hp point tag s.index vs [] [seed] pool init (by rw [List.nil_append,cover]; exact s.staged.scope) inj
    (frame_separate f) sep preGeneric ⟨(family_count _).trans small,(family_count _).trans fewer⟩ preAd ad
  have staged := stage_exchange (epoch_parameters big).1 hp point tag s.index pool inj vs [] [seed] init (frame_separate f) sep preAd ad
  let a : SecondaryCall := .publish [] (reports none none z.data.singleton.born)
  have call : a=.publish (reportHandles tag (payloads ([] : List (View (rankBudget j))))) (payloads [seed]) := by
    rw [show a=.publish [] (reports none none z.data.singleton.born) from rfl,born]
    simp [payloads,reportHandles,View.payloads]
  change SecondaryCall.Legal hp point tag j s.index a ∧ _
  refine ⟨by rw [call]; exact first,?_⟩
  apply moves.legal hp point tag (a.exec hp point tag j s.index).ret big pool inj (by rw [newCover])
  · rw [call]; exact staged
  · exact sep
  · exact fewer
  · rwa [newCover]
  · exact ad

end DCH.Parametric.Outer.Catalog
