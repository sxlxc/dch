module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexPath
import Mathlib.Tactic

/-! Segment readiness follows from endpoint reads, a linked anchor path, and the combined four-slot bound. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

variable {l t : Segment} {P : ℕ → Prop} {col : Fin 10}

def replaces (l : Segment) (us : List Reindex.Update) : Segment := {l with updates := us}

structure Unwritten (l : Segment) (i : ℕ) : Prop where
  pre : l.ends.pre ≠ some i
  post : l.ends.post ≠ some i
  first : l.ends.first ≠ some i
  last : l.ends.last ≠ some i
  top : l.ends.top ≠ some i

structure Outside (l : Segment) (i : ℕ) : Prop extends Unwritten l i where
  cache : ∀ a, (i,a) ∉ Anchor.batch l.fresh

structure Frame (M : Layout) (P : ℕ → Prop) (l : Segment) : Prop where
  external : ∀ i, P i → ¬ M.mutable i ∧ Outside l i
  metadata : ∀ i, M.mutable i → Outside l i
  fixed : ∀ z ∈ l.fresh, ∀ i ∈ Anchor.siteRows z, ¬ M.mutable i

structure StartRows (M : Layout) (h : Heap) (l : Segment) : Prop where
  pins : Pins M h l.fresh
  path : Anchor.Path h l.fresh
  ends : l.ends.Ready h

structure Audit (M : Layout) (P : ℕ → Prop) (l : Segment) (h : Heap)
    (j : Fin 10) (us : List Reindex.Update) : Prop where
  ready : (replaces l us).Ready h
  only : Only M us
  outside : ∀ i, P i → (replaces l us).Outside i
  index : ∀ i, M.mutable i →
    ((replaces l us).result j h).lookup i = (Reindex.apply h us).lookup i
  hits : ∀ i, M.mutable i →
    (busy M ((replaces l us).result j h) i).Perm (requests M l.fresh i ++ busy M h i)

theorem Unwritten.keep (a : Unwritten l i) (h : Heap) (j : Fin 10) :
    (l.ends.patch j h).lookup i = h.lookup i := by
  rw [Ends.patch,updField_lookup_ne _ _ a.top,updField_lookup_ne _ _ a.last,
    updField_lookup_ne _ _ a.first,updField_lookup_ne _ _ a.post,updField_lookup_ne _ _ a.pre]

theorem Frame.execute (a : Frame M P l) (old : StartRows M h l) (j : Fin 10)
    (cap : capacity M h (requests M l.fresh)) : ∃ us, Audit M P l h j us := by
  obtain ⟨us,go,only,books⟩ := path old.pins old.path a.fixed cap
  have keeps := only.keeps h
  have idx (i) (mi : M.mutable i) :
      ((replaces l us).result j h).lookup i = (Reindex.apply h us).lookup i := by
    have off := a.metadata i mi
    exact (off.toUnwritten.keep _ j).trans (Anchor.away off.cache)
  refine ⟨us,⟨go,?_,old.ends⟩,only,?_,idx,?_⟩
  · exact Anchor.Path.frame old.path (xs:=l.fresh.toFinset.biUnion Anchor.siteRows)
      (by
        intro i m
        obtain ⟨x,mx,mi⟩ := Finset.mem_biUnion.mp m
        exact keeps.2 i (a.fixed x (List.mem_toFinset.mp mx) i mi)) (Finset.Subset.refl _)
  · intro i m
    obtain ⟨off,k⟩ := a.external i m
    exact ⟨k.pre,k.post,k.first,k.last,k.top,k.cache,fun u mu eq => off (eq ▸ only u mu)⟩
  intro i mi
  unfold busy
  rw [idx i mi]
  exact books i

theorem busy_le (M : Layout) (h : Heap) (i : ℕ) : (busy M h i).length ≤ 4 := by
  cases eq : h.lookup i with
  | none => simp [busy,eq]
  | some r =>
    have small (w) : (cell w).length ≤ 1 := by unfold cell;split <;> simp
    simp only [busy,eq,Option.map_some,Option.getD_some,four,List.length_append]
    have a := small (r (fields M i 0))
    have b := small (r (fields M i 1))
    have c := small (r (fields M i 2))
    have d := small (r (fields M i 3))
    omega

theorem Endpoint.no_hit (a : Endpoint M h z d) (off : ¬ M.mutable i) :
    writes M z d i = [] := by
  by_cases e : (z.endAt d).kind = .established
  case neg => simp [writes,e]
  obtain ⟨_,l,m,hit⟩ := a.ready e
  have line : (z.endAt d).line = some l := m
  by_cases some : l.hitB.isSome
  case neg => simp [writes,e,line,some]
  have dest := hit.dest some
  cases eq : l.route <;> rw [eq] at dest
  · obtain ⟨v,mv,_,_,org⟩ := dest
    have ha : l.hitA = Option.some v := mv
    have ne : M.index v ≠ i := fun k => off (k ▸ org.active)
    simp [writes,e,line,eq,some,ha,ne]
  next n =>
    have ne : n ≠ i := fun k => off (k ▸ dest.2.1)
    simp [writes,e,line,eq,some,ne]

theorem Pins.no_hit (a : Pins M h ss) (off : ¬ M.mutable i) : requests M ss i = [] := by
  induction ss with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun z m => a z (.tail _ m))
    change (writes M x false i ++ writes M x true i) ++ requests M xs i = []
    rw [(a x List.mem_cons_self false).no_hit off,(a x List.mem_cons_self true).no_hit off,tail]
    rfl

theorem Audit.rest (a : Audit M P l h col us) (r : Pins M h ss)
    (cap : capacity M h (requests M (l.fresh ++ ss))) :
    capacity M ((replaces l us).result col h) (requests M ss) := by
  intro i
  by_cases hit : M.mutable i
  · have n := cap i
    simp only [requests,List.flatMap_append,List.length_append] at n
    rw [(a.hits _ hit).length_eq,List.length_append]
    unfold requests
    omega
  rw [r.no_hit hit,List.length_nil,Nat.add_zero]
  exact busy_le ..

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
