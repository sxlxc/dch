module

public import DCH.Kinetic.Batch

/-! Retiring and installing optional block records. Vacant slots carry
infinite expiration. Forced deletion removes retained stale representatives
as well as current representatives. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Tournament

def entrySet (a : Option Record) : Finset Point := (a.map Prod.fst).toFinset

def endpoint (a : Option Record) : WithTop ℝ := (a.map Prod.snd).getD ⊤

def dropMeta (s : Secondary Point) : Option Record → Secondary Point
  | none => s
  | some a => s.deactivate a.1 false

def addMeta (s : Secondary Point) : Option Record → Secondary Point
  | none => s
  | some a => s.activate a.1

def dropEntry {H D} {A : Instance H D} {t s} (st : Store A t s) (old : Option Record) :
    TimeM ℕ (Store A t (dropMeta s old)) :=
  match old with
  | none => pure st
  | some a => st.deactivate a.1 false

def addEntry {H D} {A : Instance H D} {t s} (st : Store A t s) (new : Option Record) :
    TimeM ℕ (Store A t (addMeta s new)) :=
  match new with
  | none => pure st
  | some a => st.activate a.1

theorem dropMeta_spec (s : Secondary Point) (old : Option Record) :
    (dropMeta s old).active = s.active \ entrySet old ∧ (dropMeta s old).held ⊆ s.held := by
  cases old with
  | none => simp [dropMeta,entrySet]
  | some a => simpa [dropMeta,entrySet,Finset.sdiff_singleton_eq_erase] using s.deactivate_semantics a.1 false

theorem addMeta_spec (s : Secondary Point) (new : Option Record) :
    (addMeta s new).active = entrySet new ∪ s.active ∧ (addMeta s new).held ⊆ entrySet new ∪ s.held := by
  cases new with
  | none => simp [addMeta,entrySet]
  | some a => simpa [addMeta,entrySet] using s.activate_semantics a.1

theorem dropEntry_cost {H D} {A : Instance H D} {t s} (st : Store A t s) (old : Option Record)
    (B : ℕ) (cap : s.active.card ≤ B) :
    let r := dropEntry st old
    r.time + storeCredit A (2*B) (dropMeta s old) r.ret.data ≤
      storeCredit A (2*B) s st.data + 4*storeCharge A (2*B)+1 := by
  cases old with
  | none => simp [dropEntry,dropMeta]; omega
  | some a => simpa only [dropEntry,dropMeta,Store.deactivate,deletionCharge,Bool.false_eq_true,ite_false,add_zero]
      using (deactivateData_ok A st a.1 false B cap).2

theorem addEntry_cost {H D} {A : Instance H D} {t s} (st : Store A t s) (new : Option Record)
    (B : ℕ) (cap : (entrySet new ∪ s.active).card ≤ B) :
    let r := addEntry st new
    r.time + storeCredit A (2*B) (addMeta s new) r.ret.data ≤
      storeCredit A (2*B) s st.data + 5*storeCharge A (2*B)+1 := by
  cases new with
  | none => simp [addEntry,addMeta]; omega
  | some a => exact (activateData_ok A st a.1 B (by simpa [entrySet] using cap)).2

/-- A single physical slot replaces its record and updates its tournament
leaf, even if the same line has just acquired a new expiration. -/
def swapSlot {H D h} (A : Instance H D) {t s} (st : Store A t s) (tree : Tournament.Tree h)
    (cache : Cache (Option Record) h) (r : Route h) (entry : Option Record) :=
  let old := cache.get r
  let rem := dropEntry st old
  let add := addEntry rem.ret entry
  let expiry := edit tree r (endpoint entry)
  let stored := cache.put r entry
  ((⟨expiry.ret,stored.ret,add.ret.data⟩ : Engine H h),
    (addMeta (dropMeta s old) entry,rem.time+add.time+expiry.time+stored.time+(h+1)))

theorem swapSlot_ok {H D h} (A : Instance H D) {t s} (st : Store A t s) (tree : Tournament.Tree h)
    (cache : Cache (Option Record) h) (r : Route h) (entry : Option Record) (valid : Valid tree)
    (B : ℕ) (cap₁ : s.active.card ≤ B)
    (cap₂ : (entrySet entry ∪ (s.active \ entrySet (cache.get r))).card ≤ B) :
    let old := cache.get r
    let (out,ns,work) := swapSlot A st tree cache r entry
    Valid out.events ∧ (∀ j, read out.events j = if j = r then endpoint entry else read tree j) ∧
      (∀ j, out.records.get j = if j = r then entry else cache.get j) ∧
      A.rep out.secondary ns.held t ns.history ∧
      ns.active = entrySet entry ∪ (s.active \ entrySet old) ∧ ns.held ⊆ entrySet entry ∪ s.held ∧
      work + storeCredit A (2*B) ns out.secondary ≤ storeCredit A (2*B) s st.data +
        9*storeCharge A (2*B)+10*h+5 := by
  let old := cache.get r
  let rem := dropEntry st old
  let add := addEntry rem.ret entry
  obtain ⟨ra,rh⟩ := dropMeta_spec s old
  obtain ⟨aa,ah⟩ := addMeta_spec (dropMeta s old) entry
  refine ⟨edit_valid tree valid r _,(fun j => read_edit tree r j _),(fun j => cache.get_put r j _),add.ret.correct,?_,?_,?_⟩
  · exact aa.trans (congrArg (entrySet entry ∪ ·) ra)
  · exact ah.trans (Finset.union_subset_union_right rh)
  · have hr := dropEntry_cost st old B cap₁
    have ha := addEntry_cost rem.ret entry B (by simpa only [ra] using cap₂)
    change rem.time + storeCredit A (2*B) _ rem.ret.data ≤ _ at hr
    change add.time + storeCredit A (2*B) _ add.ret.data ≤ _ at ha
    change rem.time+add.time+(edit tree r _).time+(cache.put r entry).time+(h+1)+
      storeCredit A (2*B) (addMeta (dropMeta s old) entry) add.ret.data ≤ _
    rw [edit_time,Cache.put_time]; omega

end DCH.Kinetic
