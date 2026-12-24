module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexJoint
public import DCH.Unified.Merger.DisjointCoreBack.HitBalance
import Mathlib.Tactic

/-! Each two-ended wall accounts for exactly one request to the index selected by its route. -/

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

open HitBalance (Edge edge entries)
variable {e : Edge} {x : Data} {l t : Segment} {tab : IncidentTable}

def Routed (M : Layout) (i : ℕ) (e : Edge) (b : BoundRec) :=
  b.kind = .established → ∀ l ∈ b.line, ∀ v ∈ l.hitB,
    ∃ a ∈ l.hitA, (l.route.getD (M.index a) = i ↔ e a v)

theorem routed_write (a : Routed M i e (z.endAt d)) :
    writes M z d i = if (z.endAt d).hits e then [.ptr z.addr] else [] := by
  by_cases k : (z.endAt d).kind = .established
  case neg => simp [writes,BoundRec.hits,k]
  cases eq : (z.endAt d).line with
  | none => simp [writes,BoundRec.hits,k,eq]
  | some l =>
    cases hs : l.hitB with
    | none => simp [writes,BoundRec.hits,k,eq,hs]
    | some v =>
      obtain ⟨q,mq,hit⟩ := a k l eq v hs
      have ha : l.hitA = some q := mq
      simp [writes,BoundRec.hits,k,eq,hs,ha,hit]

def Direction (M : Layout) (i : ℕ) (e : Edge) (ss : List SiteData) :=
  ∀ z ∈ ss, ∀ d, Routed M i e (z.endAt d)

theorem Direction.requests_eq (a : Direction M i e ss) :
    requests M ss i = (hitList ss e).map Word.ptr := by
  induction ss with
  | nil => rfl
  | cons z ss ih =>
    have tail := ih (fun y m => a y (.tail _ m))
    have first := a z List.mem_cons_self
    change (writes M z false i ++ writes M z true i) ++ requests M ss i =
      (([z.lo,z.hi].filterMap fun b => if b.hits e then some z.addr else none) ++
        hitList ss e).map Word.ptr
    rw [tail,routed_write (first false),routed_write (first true),List.map_append]
    simp only [SiteData.endAt,Bool.false_eq_true,ite_false,ite_true,List.filterMap_cons,List.filterMap_nil]
    split_ifs <;> rfl

theorem avoid (a : Direction M i (fun _ _ => False) ss) :
    requests M ss i = [] := by
  rw [a.requests_eq]
  simp [hitList,BoundRec.hits]

theorem four_read {R : HitSites} {f : Fin 4 → Fin 10}
    (eq : ∀ k, r (f k) = optPtr (R k)) :
    four f r = R.read.map Word.ptr := by
  have c (o : Option ℕ) : cell (optPtr o) = (o.toList.map Word.ptr) := by cases o <;> rfl
  rw [four,eq,eq,eq,eq,c,c,c,c]
  have read : R.read = (R 0).toList ++ (R 1).toList ++ (R 2).toList ++ (R 3).toList := by
    have list : List.ofFn R = [R 0,R 1,R 2,R 3] := by simp [List.ofFn_succ]
    rw [HitSites.read,list]
    cases R 0 <;> cases R 1 <;> cases R 2 <;> cases R 3 <;> rfl
  simp only [read,List.map_append]

def address (M : Layout) : HitBalance.Slot → ℕ
  | .inl v => M.index v
  | .inr c => c.addr

def Stored (M : Layout) (h : Heap) (tab : IncidentTable) (s : HitBalance.Slot) :=
  ∃ r, h.lookup (address M s) = some r ∧
    ∀ k, r (fields M (address M s) k) = optPtr (entries tab s k)

theorem Stored.busy_eq {s} (read : Stored M h tab s) :
    busy M h (address M s) = (entries tab s).read.map Word.ptr := by
  obtain ⟨_,lk,eq⟩ := read
  simp only [busy,lk,Option.map_some,Option.getD_some]
  exact four_read eq

structure Source (M : Layout) (x : Data) (h : Heap) (l t : Segment)
    (keep : Bool → List SiteData) : Prop where
  archive : ∀ d, x.archive d = (if d then t.fresh else l.fresh) ++ keep d
  active : ∀ d s, s ∈ HitBalance.slots x d → M.mutable (address M s)
  previous : ∀ d s, s ∈ HitBalance.slots x d →
    (busy M h (address M s)).Perm ((hitList (keep (!d)) (edge x d s)).map Word.ptr)
  routed : ∀ d s, s ∈ HitBalance.slots x d →
    Direction M (address M s) (edge x d s) (if d then l.fresh else t.fresh)
  opposite : ∀ d s, s ∈ HitBalance.slots x d →
    Direction M (address M s) (fun _ _ => False) (if d then t.fresh else l.fresh)

variable {keep : Bool → List SiteData} {s : HitBalance.Slot} {P : ℕ → Prop}

theorem Source.total (a : Source M x h l t keep) (m : s ∈ HitBalance.slots x d) :
    (requests M (l.fresh ++ t.fresh) (address M s) ++ busy M h (address M s)).Perm
      ((hitList (x.archive (!d)) (edge x d s)).map Word.ptr) := by
  have req := (a.routed d s m).requests_eq
  have off := avoid (a.opposite d s m)
  have u : requests M (l.fresh ++ t.fresh) (address M s) =
      requests M l.fresh (address M s) ++ requests M t.fresh (address M s) :=
    List.flatMap_append
  have eq : requests M (l.fresh ++ t.fresh) (address M s) =
      (hitList (if !d then t.fresh else l.fresh) (edge x d s)).map Word.ptr := by
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true] at req off ⊢
    · rw [u,off,List.nil_append,req]
    rw [u,off,List.append_nil,req]
  rw [eq,a.archive]
  simp only [hitList,List.flatMap_append,List.map_append]
  exact (a.previous d s m).append_left _

def Bounded (x : Data) := ∀ d s, s ∈ HitBalance.slots x d →
  (hitList (x.archive (!d)) (edge x d s)).length ≤ 4

def Full (M : Layout) (x : Data) :=
  ∀ i, M.mutable i → ∃ d s, s ∈ HitBalance.slots x d ∧ address M s = i

theorem Source.capacity (a : Source M x h l t keep) (bound : Bounded x)
    (full : Full M x) (left : Pins M h l.fresh) (right : Pins M h t.fresh) :
    capacity M h (requests M (l.fresh ++ t.fresh)) := by
  intro i
  by_cases mi : M.mutable i
  · obtain ⟨d,s,m,rfl⟩ := full i mi
    have len := (a.total m).length_eq
    rw [List.length_map,List.length_append] at len
    exact (le_of_eq ((Nat.add_comm ..).trans len)).trans (bound _ _ m)
  have pins : Pins M h (l.fresh ++ t.fresh) :=
    fun z mz => (List.mem_append.mp mz).elim (left z) (right z)
  rw [pins.no_hit mi,List.length_nil,Nat.add_zero]
  exact busy_le ..

theorem Finished.indexed (done : Finished M P h l t us vs) (a : Source M x h l t keep)
    (stored : ∀ d s, s ∈ HitBalance.slots x d →
      Stored M (siteHeap (replaces l us) (replaces t vs) h) tab s) :
    HitIndex x tab := by
  have eq (d : Bool) (s) (m : s ∈ HitBalance.slots x d) :
      (entries tab s).read.Perm (hitList (x.archive (!d)) (edge x d s)) := by
    have perm := (done.hits (a.active d s m)).trans (a.total m)
    apply (List.map_perm_map_iff (show Function.Injective Word.ptr from
      fun _ _ m => Word.ptr.inj m)).mp
    rw [←(stored d s m).busy_eq]
    exact perm
  exact ⟨fun d v m => eq d (.inl v) (by simpa [HitBalance.slots] using m),
    fun d c m => eq d (.inr c) (by simpa [HitBalance.slots] using m)⟩

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
