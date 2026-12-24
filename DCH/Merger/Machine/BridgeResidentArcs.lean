module

public import DCH.Merger.Machine.BridgeIncidentSlots

/-! Persistent, endpoint-indexed public mixed arcs. Each occupied slot
certifies its actual opposing contact and the two source shells facing
the crossing, directed ray or gap. Looking up either pivot produces the
complete bounded geometric seed packet required by Remove. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

structure Data.Valid (V S : Finset Point) (p : Point) (left : Bool) (r : Data) : Prop where
  contact : r.contact.point∈S
  adjacent : if left then Adjacent (upperVertices (V∪S : Finset Point)) p r.contact.point
    else Adjacent (upperVertices (S∪V : Finset Point)) r.contact.point p
  event : if left then BridgeEvent V S p r.contact.point r.facing.point r.other.point
    else BridgeEvent S V r.contact.point p r.other.point r.facing.point

def Data.Valid.seed {V S p l a} (h : Data.Valid V S p l a) : IncidentSeed V S p := by
  cases l
  · exact .right a.contact.point a.other.point a.facing.point h.contact h.adjacent h.event
  · exact .left a.contact.point a.facing.point a.other.point h.contact h.adjacent h.event

theorem Data.Valid.matches {V S p l a} (h : Data.Valid V S p l a) (row : ℕ) : Matches l (a.atRow row) h.seed := by cases l <;> exact ⟨rfl,rfl,rfl⟩

theorem Data.Valid.edge {V S p l a} (h : Data.Valid V S p l a) :
    h.seed.edge=if l then (p,a.contact.point) else (a.contact.point,p) := by cases l <;> rfl

structure Atlas (I : Inputs) (xs : Bool→List Cell) where
  data : Point→Bool→Option Data
  genuine : ∀ d c,c∈xs d → ∀ left r,data c.point left=some r → r.Valid (I.side d).toFinset (I.side (!d)).toFinset c.point left
  members : ∀ d c,c∈xs d → ∀ left r,data c.point left=some r → r.facing∈xs d ∧ r.other∈xs (!d) ∧ r.contact∈xs (!d)
  covers : ∀ d c,c∈xs d → ∀ left (q : Point),q∈(I.side (!d)).toFinset →
    (if left then Mixed I.left.toFinset I.right.toFinset c.point q else Mixed I.left.toFinset I.right.toFinset q c.point) →
    (if left then Adjacent (upperVertices I.points) c.point q else Adjacent (upperVertices I.points) q c.point) →
    ∃ r∈data c.point left,r.contact.point=q

structure Atlas.Stored {I xs} (A : Atlas I xs) (h : Storage) (loc : Point→ℕ) (room : Point→Bool→ℕ) : Prop where
  slots : ∀ d c,c∈xs d → Slots h (loc c.point) (room c.point) (A.data c.point)
  backlink : ∀ d c,c∈xs d → read h c.addr 2=some (.ptr (loc c.point))

private theorem different {V S p} {a b : IncidentSeed V S p} (l : face a=false) (r : face b=true) : a.edge≠b.edge := by
  have endA : a.edge.2=p := by cases a <;> simp_all [face,IncidentSeed.edge]
  have startB : b.edge.1=p := by cases b <;> simp_all [face,IncidentSeed.edge]
  intro eq
  have strict := a.adjacent.2.2.1
  exact strict.ne (congrArg Prod.fst (congrArg Prod.fst eq |>.trans (startB.trans endA.symm)))

def checkedSeed {V S p l} : (raw : Option Data) →
    (∀ r,raw=some r → r.Valid V S p l) → Option (IncidentSeed V S p)
  | none,_ => none
  | some r,valid => some (valid r rfl).seed

def Atlas.seedAt {I xs} (A : Atlas I xs) (d : Bool) (p : Cell) (mem : p∈xs d) (l : Bool) :
    Option (IncidentSeed (I.side d).toFinset (I.side (!d)).toFinset p.point) :=
  checkedSeed (A.data p.point l) (A.genuine d p mem l)

private theorem checked_none {V S p l raw} (valid : ∀ r,raw=some r → r.Valid V S p l) (h : raw=none) :
    checkedSeed raw valid=none := by subst raw; rfl

private theorem checked_some {V S p l raw} (valid : ∀ r,raw=some r → r.Valid V S p l) {r} (h : raw=some r) :
    checkedSeed raw valid=some (valid r h).seed := by subst raw; rfl

theorem Atlas.packet {I xs} (A : Atlas I xs) (d : Bool) (p : Cell) (m : p∈xs d) (own : p.point∈(I.side d).toFinset) :
    let seeds := A.seedAt d p m
    ∃ P : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset p.point,
      (∀ u,u∈P.rows ↔ ∃ l,seeds l=some u) ∧
      ∀ l i,slotMatches l (descriptor (A.data p.point l) i) (seeds l) := by
  let seeds := A.seedAt d p m
  have shape (l : Bool) (i : ℕ) : slotMatches l (descriptor (A.data p.point l) i) (seeds l) := by
    cases h : A.data p.point l with
    | none =>
      rw [show seeds l=none from checked_none (A.genuine d p m l) h]
      simp [descriptor,slotMatches]
    | some r =>
      rw [show seeds l=some (A.genuine d p m l r h).seed from checked_some (A.genuine d p m l) h]
      simpa [descriptor,slotMatches,h] using (A.genuine d p m l r h).matches i
  have side (l : Bool) {u} (h : seeds l=some u) : face u=l := by
    cases raw : A.data p.point l with
    | none => simp [seeds,Atlas.seedAt,checked_none (A.genuine d p m l) raw] at h
    | some r => exact (show Matches l (r.atRow 0) u by simpa [raw,h,descriptor,slotMatches] using shape l 0).1.symm
  let es := (seeds false).toList++(seeds true).toList
  have belongs (u) : u∈es ↔ ∃ l,seeds l=some u := by
    simp only [es,List.mem_append,Option.mem_toList]
    constructor
    · rintro (h|h);exact ⟨false,h⟩;exact ⟨true,h⟩
    · rintro ⟨l,h⟩;cases l;exact Or.inl h;exact Or.inr h
  have covered (x y : Point) (adj : Adjacent (upperVertices ((I.side d).toFinset∪(I.side (!d)).toFinset : Finset Point)) x y)
      (mixed : Mixed (I.side d).toFinset (I.side (!d)).toFinset x y) (piv : x=p.point ∨ y=p.point) :
      ∃ u∈es,u.edge=(x,y) := by
    have old : Adjacent (upperVertices I.points) x y := side_union I d ▸ adj
    have proper : Mixed I.left.toFinset I.right.toFinset x y := by
      cases d
      · exact mixed
      · exact mixed.symm
    rcases piv with rfl|rfl
    · have opp : y∈(I.side (!d)).toFinset := mixed.elim (fun h => h.2.2.1) (fun h => (h.2.1 own).elim)
      obtain ⟨r,h,at_⟩ := A.covers d p m true y opp proper old
      let valid := A.genuine d p m true r h
      exact ⟨valid.seed,(belongs _).mpr ⟨true,checked_some (A.genuine d p m true) h⟩,by rw [valid.edge];simp [at_]⟩
    · have opp : x∈(I.side (!d)).toFinset := mixed.elim (fun h => (h.2.2.2 own).elim) And.left
      obtain ⟨r,h,at_⟩ := A.covers d p m false x opp proper old
      let valid := A.genuine d p m false r h
      exact ⟨valid.seed,(belongs _).mpr ⟨false,checked_some (A.genuine d p m false) h⟩,by rw [valid.edge];simp [at_]⟩
  refine ⟨⟨es,?_,?_,covered⟩,belongs,shape⟩
  · cases a : seeds false <;> cases b : seeds true <;> simp [es,a,b]
  · cases a : seeds false <;> cases b : seeds true <;> first | solve | simp [es,a,b] | simp [es,a,b,different (side false a) (side true b)]

end DCH.Merger.Physical.BridgeCode.Capture
