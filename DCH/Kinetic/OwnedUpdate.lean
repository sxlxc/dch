module

public import DCH.Kinetic.OwnerTable

/-! External line handles are direct cell addresses. A promotion traverses
exactly its retired blocks' address lists to preserve all live handles. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Cslib.Algorithms.Lean Rebuild

structure Directory.OK {h} (d : Directory h) (lines : Route h → Finset Point) (weight : Route h → ℕ) : Prop where
  allocated : ∀ i c, d.cells i = some c → i < d.fresh
  points : ∀ r q, q ∈ lines r ↔ ∃ i c, d.cells i = some c ∧ c.slot = r ∧ c.live = true ∧ c.line = q
  refers : ∀ i r, i ∈ d.handles.get r ↔ ∃ c, d.cells i = some c ∧ c.slot = r
  sizes : ∀ r, (d.handles.get r).length = weight r
  unique : ∀ i j a b, d.cells i = some a → d.cells j = some b → a.live = true → b.live = true →
    a.line = b.line → i = j

theorem Directory.kill_ok {h} (d : Directory h) (L W) (ok : d.OK L W) (i : Address) (c : Cell h)
    (cell : d.cells i = some c) (alive : c.live = true) :
    (d.kill i).OK (fun r => if r=c.slot then (L r).erase c.line else L r) W := by
  let next := {c with live := false}
  have self : (d.kill i).cells i = some next := by simp [kill,cell,next]
  have other (j : Address) (ne : j ≠ i) : (d.kill i).cells j = d.cells j := Function.update_of_ne ne ..
  have recover {j z} (hz : (d.kill i).cells j = some z) (hz' : z.live = true) : d.cells j = some z ∧ j ≠ i := by
    by_cases e : j = i
    · subst j; have eq := Option.some.inj (self.symm.trans hz); subst z; contradiction
    · exact ⟨(other j e).symm.trans hz,e⟩
  constructor
  · intro j z hz
    by_cases e : j=i
    · subst j; exact ok.allocated _ _ cell
    · exact ok.allocated _ _ ((other j e).symm.trans hz)
  · intro r q
    constructor
    · intro hm
      have hq : q ∈ L r := by split at hm <;> simp_all
      obtain ⟨j,z,old,sr,az,eq⟩ := (ok.points r q).1 hq
      have ne : j ≠ i := by
        rintro rfl; obtain rfl := Option.some.inj (old.symm.trans cell)
        rw [←sr,ite_eq_left rfl] at hm
        exact (Finset.mem_erase.mp hm).1 eq.symm
      exact ⟨j,z,(other j ne).trans old,sr,az,eq⟩
    · rintro ⟨j,z,new,sr,az,eq⟩
      obtain ⟨old,ne⟩ := recover new az
      have stored := (ok.points r q).2 ⟨j,z,old,sr,az,eq⟩
      split
      · refine Finset.mem_erase.mpr ⟨fun h => ne (ok.unique j i z c old cell az alive (eq.trans h)),stored⟩
      · exact stored
  · intro j r
    change j ∈ d.handles.get r ↔ _
    rw [ok.refers j r]
    by_cases ne : j=i
    · subst j; simp [self,cell,next]
    · rw [other j ne]
  · exact ok.sizes
  · intro j k a b ja kb aa ab eq
    exact ok.unique j k a b (recover ja aa).1 (recover kb ab).1 aa ab eq

/-- Reading an external handle supplies both the primary line and its current
owning slot. A successful deletion invalidates exactly that handle. -/
def deleteHandle {K H D h t} (P : Primary K) {A : Instance H D} (s : Layer K A t h) (d : Directory h)
    (i : Address) : TimeM ℕ (Option (Layer K A t h × Directory h)) :=
  match d.cells i with
  | some c => if c.live then
      let step := s.eraseAt P c.slot c.line
      ⟨some (step.ret,d.kill i),step.time+3⟩
    else ⟨none,1⟩
  | none => ⟨none,1⟩

theorem deleteHandle_ok {K H D h t} (P : Primary K) {A : Instance H D} (s : Layer K A t h)
    (ok : s.OK P) (d : Directory h)
    (dir : d.OK (fun r => P.lines (s.blocks.get r)) (fun r => P.weight (s.blocks.get r)))
    (mon : Monotone D) (i : Address) (c : Cell h) (cell : d.cells i = some c) (alive : c.live = true)
    (p depth B : ℕ) (cap : s.ranks.flatten.length ≤ B) :
    let out := deleteHandle P s d i
    ∃ next tab, out.ret = some (next,tab) ∧ next.OK P ∧ next.live P = (s.live P).erase c.line ∧
      tab.OK (fun r => P.lines (next.blocks.get r)) (fun r => P.weight (next.blocks.get r)) ∧
      out.time + next.credit P p depth B ≤ s.credit P p depth B + 2*P.factor*logBudget (P.weight (s.blocks.get c.slot))+
        13*storeCharge A (2*B)+14*h+11+A.factor*(D (2*B)+1) := by
  have mem := (dir.points c.slot c.line).2 ⟨i,c,cell,rfl,alive,rfl⟩
  let step := s.eraseAt P c.slot c.line
  obtain ⟨ok',live,cost⟩ := deletion_credit P s ok mon c.slot c.line mem p depth B cap
  obtain ⟨_,_,weights,_⟩ := eraseAt_correct P s ok mon c.slot c.line mem B cap
  have sets (j : Route h) : P.lines (step.ret.blocks.get j) =
      if j=c.slot then (P.lines (s.blocks.get j)).erase c.line else P.lines (s.blocks.get j) := by
    by_cases e : j=c.slot
    · subst j
      have v : step.ret.blocks.get c.slot = (P.erase (s.blocks.get c.slot) c.line).ret := by simp [step,Layer.eraseAt,Cache.get_put]
      rw [v,P.erase_set _ _ mem,ite_eq_left rfl]
    · simp [step,Layer.eraseAt,Cache.get_put,e]
  refine ⟨step.ret,d.kill i,by simp [deleteHandle,cell,alive,step],ok',live,?_,?_⟩
  · change ∀ j, P.weight (step.ret.blocks.get j) = P.weight (s.blocks.get j) at weights
    rw [funext sets,funext weights]; exact d.kill_ok _ _ dir i c cell alive
  · simp only [deleteHandle,cell,alive,ite_true]
    change step.time+3+step.ret.credit P p depth B ≤ _
    change step.time+step.ret.credit P p depth B ≤ _ at cost
    omega

end DCH.Kinetic
