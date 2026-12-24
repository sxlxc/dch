module

public import DCH.Merger.Program
public import DCH.Merger.SpliceLocality
public import DCH.Parametric.OuterTrace

/-! Per-merger caller bases carry an extra field containing the original
line-record address. Marshalled input streams already carry their line
tickets. A read of an output locator follows its base pointer and reads
that field; no coordinate search takes place. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Ticket

open Merger Kinetic Cslib.Algorithms.Lean
open scoped Classical
abbrev Named := Point × ℕ
abbrev Fields := ℕ → Option ℕ

/-- The projection is a specification of an already tagged input stream. -/
def named (id : Point → ℕ) (xs : List Point) : List Named := xs.map (fun p => (p,id p))

def wire : List (Point × ℕ) → List Named → List (ℕ × ℕ)
  | (_,addr)::ps, (_,handle)::qs => (addr,handle)::wire ps qs
  | _,_ => []

theorem wire_named (id : Point → ℕ) (xs : List (Point × ℕ)) :
    wire xs (named id (xs.map Prod.fst)) = xs.map (fun (p,a) => (a,id p)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨p,a⟩ := x; exact congrArg ((a,id p)::·) ih

def write (src : Fields) : List (ℕ × ℕ) → Fields
  | [] => src
  | (a,i)::xs => Function.update (write src xs) a (some i)

theorem write_preserves (src : Fields) (xs : List (ℕ × ℕ)) (a i : ℕ)
    (allOk : ∀ j, (a,j) ∈ xs → j=i)
    (bound : src a=some i ∨ (a,i) ∈ xs) : write src xs a=some i := by
  induction xs with
  | nil => simpa [write] using bound
  | cons x xs ih =>
    obtain ⟨b,j⟩ := x
    by_cases eq : a=b
    · subst b; simp [write,allOk j List.mem_cons_self]
    · rw [write,Function.update_of_ne eq]
      apply ih (fun h m => allOk _ (List.mem_cons_of_mem _ m)) (bound.imp_right (fun m =>
        (List.mem_cons.mp m).resolve_left (fun e => eq (congrArg Prod.fst e))))

def read {P : Program} (s : P.machine.State) (fields : Fields) (loc : ℕ) : Option Named := do
  let base ← P.baseOf s loc
  let p ← P.pointAt s base
  let i ← fields base
  pure (p,i)

def readMany {P : Program} (s : P.machine.State) (fields : Fields) : List ℕ → TimeM ℕ (Option (List Named))
  | [] => ⟨some [],1⟩
  | a::as =>
    let z := readMany s fields as
    ⟨(read s fields a).bind (fun e => z.ret.map (e::·)),z.time+6⟩

def Holds (fields : Fields) (id : Point → ℕ) (I : Inputs) (bases : Bases) :=
  ∀ d p, p ∈ I.side d → fields (bases d p) = some (id p)

theorem locator {P rep φ C} (hs : BaseIdentity P rep φ C) {s I loc bases} (ok : rep s I loc bases)
    (fields : Fields) (id : Point → ℕ) (tags : Holds fields id I bases) {p : Point} (visible : p ∈ I.visible) :
    read (P := P) s fields (loc.locate p) = some (p,id p) := by
  obtain ⟨a,⟨d,mem,rfl⟩,base⟩ := hs.deref _ _ _ _ ok p visible
  simp [read,base,hs.stored _ _ _ _ ok d p mem,tags d p mem]

theorem read_output {P rep φ C} (hs : BaseIdentity P rep φ C) {s I loc bases} (ok : rep s I loc bases)
    (fields : Fields) (id : Point → ℕ) (tags : Holds fields id I bases) (xs : List Point)
    (seen : ∀ p ∈ xs, p ∈ I.visible) :
    let out := readMany (P := P) s fields (xs.map loc.locate)
    out.ret = some (named id xs) ∧ out.time = 6*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    have next := ih (fun a h => seen _ (List.mem_cons_of_mem _ h))
    simp [readMany,locator hs ok fields id tags (seen p List.mem_cons_self),next.1,next.2,named]
    omega

theorem init_fields {P rep φ C} (hs : BaseIdentity P rep φ C) {s I loc bases} (ok : rep s I loc bases)
    (id : Point → ℕ) (a b : List (Point × ℕ)) (left : a.map Prod.fst=I.left) (right : b.map Prod.fst=I.right)
    (bindL : ∀ p addr, (p,addr) ∈ a → bases false p=addr) (bindR : ∀ p addr, (p,addr) ∈ b → bases true p=addr) :
    Holds (write (fun _ => none) (wire a (named id I.left)++wire b (named id I.right))) id I bases := by
  rw [←left,←right,wire_named,wire_named]
  intro d p hp
  have collision {e : Bool} {q : Point} (hq : q ∈ I.side e) (same : bases e q=bases d p) : q=p := by
    exact Option.some.inj ((hs.stored _ _ _ _ ok e q hq).symm.trans
      (same ▸ hs.stored _ _ _ _ ok d p hp))
  have member (e : Bool) (ls : List (Point × ℕ)) (side : ls.map Prod.fst=I.side e)
      {q addr} (mem : (q,addr) ∈ ls) : q ∈ I.side e := side ▸ List.mem_map_of_mem mem
  apply write_preserves
  · intro j hm
    rcases List.mem_append.mp hm with m|m
    · obtain ⟨⟨q,c⟩,inq,he⟩ := List.mem_map.mp m
      obtain ⟨ha,hi⟩ := Prod.mk.inj he
      exact hi ▸ congrArg id (collision (member false a left inq) ((bindL q c inq).trans ha))
    · obtain ⟨⟨q,c⟩,inq,he⟩ := List.mem_map.mp m
      obtain ⟨ha,hi⟩ := Prod.mk.inj he
      exact hi ▸ congrArg id (collision (member true b right inq) ((bindR q c inq).trans ha))
  · right
    cases d with
    | false =>
      have h : p ∈ a.map Prod.fst := left ▸ hp
      obtain ⟨⟨q,c⟩,m,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(q,c),m,by simp [bindL q c m]⟩)
    | true =>
      have h : p ∈ b.map Prod.fst := right ▸ hp
      obtain ⟨⟨q,c⟩,m,rfl⟩ := List.mem_map.mp h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(q,c),m,by simp [bindR q c m]⟩)

theorem splice_members {I : Inputs} (legal : I.Legal) (d : Bool) (p : Point) (L : List Point)
    (inSide : p ∈ I.side d) (q : Point) :
    q ∈ (I.replace d p L).side d ↔ (q ∈ I.side d ∧ q≠p) ∨ q∈L := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem inSide
  have chain := legal.side_canonical d
  have uniq := (upperChain_increasing (I.side d).toFinset).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [←chain,eq] at uniq
  have before : p ∉ pre := fun m => (List.nodup_append.mp uniq).2.2 p m p List.mem_cons_self rfl
  have after := (List.nodup_cons.mp (List.nodup_append.mp uniq).2.1).1
  have formula : (I.replace d p L).side d=Merger.splice p L (I.side d) := by cases d <;> rfl
  rw [formula,eq,Merger.splice_at _ _ _ _ before]
  simp only [List.mem_append,List.mem_cons]
  grind

theorem next_fields {P rep φ C} (hs : BaseIdentity P rep φ C) {s' I loc' bases bases' d p L}
    (source : I.Legal) (allowed : LegalReplace I d p L) (ok : rep s' (I.replace d p L) loc' bases')
    (id : Point → ℕ) (old : Fields) (valid : Holds old id I bases) (entries : List (Point × ℕ))
    (coords : entries.map Prod.fst = L) (moved : Bases.update bases bases' I d p entries) :
    Holds (write old (wire entries (named id L))) id (I.replace d p L) bases' := by
  rw [←coords,wire_named]
  intro e q hq
  rw [coords] at hq
  have present {v n} (mem : (v,n) ∈ entries) : v ∈ (I.replace d p L).side d :=
    (splice_members source d p L allowed.present v).mpr (.inr (coords ▸ List.mem_map_of_mem mem))
  apply write_preserves
  · intro j hj
    obtain ⟨⟨v,n⟩,mem,he⟩ := List.mem_map.mp hj
    obtain ⟨ha,hi⟩ := Prod.mk.inj he
    have same := (moved.2 v n mem).trans ha
    have eq := Option.some.inj ((hs.stored _ _ _ _ ok d v (present mem)).symm.trans
      (same ▸ hs.stored _ _ _ _ ok e q hq))
    exact hi ▸ congrArg id eq
  · by_cases isD : e=d
    · subst e
      rcases (splice_members source d p L allowed.present q).mp hq with ⟨prior,ne⟩|inserted
      · left; rw [moved.1 d q prior (.inr ne)]; exact valid d q prior
      · have h : q ∈ entries.map Prod.fst := coords ▸ inserted
        obtain ⟨⟨v,c⟩,mem,rfl⟩ := List.mem_map.mp h
        right; exact List.mem_map.mpr ⟨(v,c),mem,by simp [moved.2 v c mem]⟩
    · have prior : q ∈ I.side e := by cases e <;> cases d <;> simp_all [Inputs.side,Inputs.replace,Inputs.write]
      left; rw [moved.1 e q prior (.inl isD)]; exact valid e q prior

end DCH.Parametric.Ticket
