module

public import DCH.Merger.LostEqualityWindows
public import DCH.Merger.Machine.LostEqualityProjection
public import DCH.Merger.Machine.ReplaceChooseGuard

/-! The lookup invariant records all occupied and empty equality slots.
It is keyed by the pivot coordinate and direction and stores the physical
address of the equality, including at a newly created source handle. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode LostEquality Historical Set GuardIndex Overlay
open scoped Classical

abbrev Log := List ((Point×Bool)×ℕ)

def logOf {S V G} {table : CandidateTable S} (row : EdgeEquality S V G→EndRow)
    {a b : SiteEnd S V G} (ss : Sites table a b) : Log :=
  (rows (fun e => (row e).pair) ss).map (fun v => (v.key,(row v.contact).addr))

def Cache (h : Storage) (D : Set Point) (room : Point→ℕ) (side : Bool) (xs : Log) :=
  ∀p∈D,∀d : Bool,(∀i,((p,d),i)∈xs → read h (room p) (field side d)=some (.ptr i)) ∧
    ((∀i,((p,d),i)∉xs) → read h (room p) (field side d)=some .nil)

def cacheSlot (xs : Log) (q : Point) (d : Bool) : Option ℕ :=
  if has : ∃i,((q,d),i)∈xs then some has.choose else none

theorem Cache.read {h D room side xs} (c : Cache h D room side xs) {q} (m : q∈D) (d : Bool) :
    read h (room q) (field side d)=some (name (cacheSlot xs q d)) := by
  unfold cacheSlot
  split
  next yes => exact (c q m d).1 _ yes.choose_spec
  next no => exact (c q m d).2 (fun i e => no ⟨i,e⟩)

theorem Cache.slot {S V G} {table : CandidateTable S} {a b : SiteEnd S V G} {ss : Sites table a b} {row : EdgeEquality S V G→EndRow}
    {h D room side} (c : Cache h D room side (logOf row ss)) (faces : ∀e,Facing e (row e).pair)
    {loc : SiteEnd S V G→ℕ} (id : ∀e,loc (.equality e)=(row e).addr) {d p z} (inside : p∈D) (edge : nextTo V p d z)
    (range : z.1∈Icc a.point.1 b.point.1) (inner : InnerSpan (UpperChain (discretize V G)) p.1)
    (pivot : roof (UpperChain S) p.1<roof (UpperChain (discretize V G)) p.1) :
    WorkingGuard.Slot d ss loc z.1 (name (cacheSlot (logOf row ss) p d)) := by
  have spec := rows_spec _ faces ss d edge range inner pivot
  have rd := c.read inside d
  constructor
  · intro zone
    have no (i) : ((p,d),i)∉logOf row ss := by
      intro m;obtain ⟨⟨q,g,e⟩,mem,coords⟩ := List.mem_map.mp m
      obtain ⟨eq1,eq2⟩ := Prod.mk.inj (Prod.mk.inj coords).1
      change q=p at eq1;change g=d at eq2;subst q g
      exact (show roof (UpperChain S) z.1≤roof (UpperChain (discretize V G)) z.1 from zone).not_gt ((spec e).mp mem).1
    exact Option.some.inj (rd.symm.trans ((c p inside d).2 no))
  · intro e below near
    have hit := (spec e).mpr ⟨lt_of_not_ge below,near⟩
    exact id e ▸ Option.some.inj (rd.symm.trans ((c p inside d).1 _ (List.mem_map_of_mem (f:=fun v => (v.key,(row v.contact).addr)) hit)))

def Effect (h k : Storage) (D : Set Point) (room : Point→ℕ) (side retire : Bool) (xs : Log) :=
  ∀p∈D,∀d : Bool,(∀i,((p,d),i)∈xs → read k (room p) (field side d)=some (if retire then .nil else .ptr i)) ∧
    ((∀i,((p,d),i)∉xs) → read k (room p) (field side d)=read h (room p) (field side d))

theorem Effect.retire {h k D room side xs framed whole} (e : Effect h k D room side true xs) (c : Cache h D room side whole)
    (union_ : ∀a,a∈whole ↔ a∈xs ∨ a∈framed) (apart : ∀k i j,(k,i)∈xs → (k,j)∉framed) : Cache k D room side framed := by
  intro p m d
  constructor
  · intro i mi
    exact ((e p m d).2 (fun j mj => apart _ j i mj mi)).trans ((c p m d).1 i ((union_ _).2 (.inr mi)))
  · intro no
    by_cases some_ : ∃i,((p,d),i)∈xs
    · obtain ⟨i,mi⟩ := some_;exact (e p m d).1 i mi
    · exact ((e p m d).2 (fun j mj => some_ ⟨j,mj⟩)).trans ((c p m d).2 (fun i hit => ((union_ _).1 hit).elim (fun h => some_ ⟨i,h⟩) (no i)))

theorem Effect.install {h k D room side xs framed whole} (e : Effect h k D room side false xs) (c : Cache h D room side framed)
    (union_ : ∀a,a∈whole ↔ a∈xs ∨ a∈framed) (apart : ∀k i j,(k,i)∈xs → (k,j)∉framed) : Cache k D room side whole := by
  intro p m d
  constructor
  · intro i mi
    rcases (union_ _).1 mi with hit|stay
    · exact (e p m d).1 _ hit
    · exact ((e p m d).2 (fun j mj => apart _ j i mj stay)).trans ((c p m d).1 _ stay)
  · intro no
    exact ((e p m d).2 (fun i mi => no i ((union_ _).2 (.inl mi)))).trans ((c p m d).2 (fun i mi => no i ((union_ _).2 (.inr mi))))

variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G

theorem SiteImage.effect {row : E→EndRow} (cols : ∀e,(row e).column=e.point.1) (faces : ∀e,Facing e (row e).pair)
    {a b : End} {ss : Sites table a b} {xs} (img : SiteImage row ss xs) (h : Storage) (D : Set Point) (room : Point→ℕ)
    (side retire : Bool) (live : ∀p∈D,room p∈h.keys) (apart : ∀p∈D,∀v∈rows (fun e => (row e).pair) ss,room v.pivot=room p → v.pivot=p) :
    Effect h (patch room side retire xs h) D room side retire (logOf row ss) := by
  intro p m d
  rw [img.project cols]
  have unique := unique_keys _ faces ss
  constructor
  · intro i mi
    obtain ⟨⟨q,g,e⟩,mem,coords⟩ := List.mem_map.mp mi
    obtain ⟨id,rfl⟩ := Prod.mk.inj coords
    obtain ⟨eq1,eq2⟩ := Prod.mk.inj id
    change q=p at eq1;change g=d at eq2;subst q g
    apply present_read room side retire _ p d e mem (apart p m) _ h (live p m)
    intro j mj
    have same := List.inj_on_of_nodup_map unique mj mem (show (Entry.mk p d j).key=(Entry.mk p d e).key from rfl)
    exact congrArg Entry.contact same
  · intro miss
    apply absent_read room side retire _ p d (apart p m)
    intro e hit;exact miss (row e).addr (List.mem_map_of_mem (f:=fun v => (v.key,(row v.contact).addr)) hit)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
