module

public import DCH.Kinetic.EpochLoad

/-! A global rebuild scans the issued handles and transfers each live line to
a fresh epoch. A deleted handle can share its old point coordinates with a
later insertion. Only the address of that later insertion is rebound. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean

def scanHandles (lookup : Address → Option Point) : List Address → TimeM ℕ (List (Address × Point))
  | [] => ⟨[],1⟩
  | i::rest =>
    let tail := scanHandles lookup rest
    match lookup i with
    | none => ⟨tail.ret,tail.time+4⟩
    | some p => ⟨(i,p)::tail.ret,tail.time+5⟩

theorem scanHandles_spec (lookup : Address → Option Point) (ids : List Address) :
    let scan := scanHandles lookup ids
    (∀ i a, (i,a) ∈ scan.ret ↔ i ∈ ids ∧ lookup i = some a) ∧
      (scan.ret.map Prod.fst).Sublist ids ∧ scan.time ≤ 5*ids.length+1 := by
  induction ids with
  | nil => simp [scanHandles]
  | cons i rest ih =>
    obtain ⟨occ,sub,cost⟩ := ih
    cases val : lookup i with
    | none =>
      simp only [scanHandles,val,List.length_cons]
      exact ⟨by intro k a; rw [occ,List.mem_cons]; aesop,sub.cons i,by omega⟩
    | some p =>
      simp only [scanHandles,val,List.length_cons,List.map_cons]
      refine ⟨?_,sub.cons_cons i,by omega⟩
      intro k a
      rw [List.mem_cons,occ,List.mem_cons,Prod.mk.injEq]
      constructor
      · rintro (⟨rfl,rfl⟩ | ⟨inside,read⟩)
        · exact ⟨Or.inl rfl,val⟩
        · exact ⟨Or.inr inside,read⟩
      · rintro ⟨rfl | inside,read⟩
        · exact Or.inl ⟨rfl,Option.some.inj (read.symm.trans val)⟩
        · exact Or.inr ⟨inside,read⟩

/-- The old epoch and its public indirection table induce the lookup function.
Charging its two address dereferences is included in the linear scan. -/
def rebuild {K H D} (P : Primary K) (A : Instance H D) (j : ℕ) (t : ℝ)
    (ids : List Address) (lookup : Address → Option Point) : TimeM ℕ (Option (Loaded K H A j t)) :=
  let scan := scanHandles lookup ids
  let z := loadLines P (EpochState.empty P A j t) scan.ret
  ⟨z.ret,scan.time+z.time⟩

theorem rebuild_ok {K H D} (P : Primary K) (A : Instance H D) {j : ℕ} (t : ℝ) (ids : List Address)
    (lookup : Address → Option Point) (S : Finset Point) (nd : ids.Nodup)
    (complete : ∀ i a, lookup i = some a → i ∈ ids)
    (unique : ∀ i k a, lookup i = some a → lookup k = some a → i = k)
    (stored : ∀ a, a ∈ S ↔ ∃ i, lookup i = some a)
    (large : 256 ≤ j) (fits : S.card ≤ 2^(j+1)) :
    let out := rebuild P A j t ids lookup
    ∃ z, out.ret = some z ∧ z.state.OK P S.card ∧ z.state.layer.live P = S ∧
      z.read = lookup ∧ z.state.directory.fresh = S.card ∧
      (∀ i k, z.location i = some k → i ∈ ids ∧ k < z.state.directory.fresh) ∧
      out.time+z.state.credit P ≤ 5*ids.length+S.card*(3000*(A.factor+P.factor+1)*j+2)+2 := by
  let records := (scanHandles lookup ids).ret
  obtain ⟨mem,sub,cost⟩ := scanHandles_spec lookup ids
  change ∀ i a, (i,a) ∈ records ↔ _ at mem
  have keys : (records.map Prod.fst).Nodup := nd.sublist sub
  have distinct : (records.map Prod.snd).Nodup := by
    apply List.Nodup.map_on
    · rintro ⟨i,a⟩ hi ⟨k,b⟩ hk eq
      change a = b at eq; subst b; congr 1
      exact unique i k a ((mem i a).1 hi).2 ((mem k a).1 hk).2
    · exact keys.of_map _
  have all : (records.map Prod.snd).toFinset = S := by
    ext a
    simp only [List.mem_toFinset,List.mem_map,stored]
    constructor
    · rintro ⟨⟨i,b⟩,hi,rfl⟩; exact ⟨i,((mem i b).1 hi).2⟩
    · rintro ⟨i,read⟩; exact ⟨(i,a),(mem i a).2 ⟨complete i a read,read⟩,rfl⟩
  have size : records.length = S.card := by
    rw [←all,List.toFinset_card_of_nodup distinct,List.length_map]
  let empty := EpochState.empty P A j t
  have init := EpochState.empty_valid P A j t
  have noLines : empty.layer.live P = ∅ := rfl
  obtain ⟨z,ret,ok,live,fresh,_,placed,absent,pay⟩ := loadLines_ok P records empty init.1 keys distinct
    (by simp [noLines]) large (by simp [size,fits])
  have emptyFresh : empty.directory.fresh = 0 := rfl
  refine ⟨z,ret,by simpa [size] using ok,by simpa [noLines,all] using live,?_,by simpa [emptyFresh,size] using fresh,?_,?_⟩
  · funext i
    cases read : lookup i with
    | some a => exact placed i a ((mem i a).2 ⟨complete i a read,read⟩)
    | none =>
      have skip : i ∉ records.map Prod.fst := by
        rintro present
        obtain ⟨⟨k,a⟩,hk,rfl⟩ := List.mem_map.mp present
        have := ((mem k a).1 hk).2; simp [read] at this
      simp [Loaded.read,absent i skip]
  · intro i k hk
    by_cases member : i ∈ records.map Prod.fst
    · obtain ⟨⟨i,a⟩,inList,rfl⟩ := List.mem_map.mp member
      have read := placed i a inList
      simp only [Loaded.read,hk,Option.bind_some] at read
      obtain ⟨c,cell,_,_⟩ := Directory.live_of_read read
      exact ⟨((mem i a).1 inList).1,ok.2.2.allocated k c cell⟩
    · simp [absent i member] at hk
  · rw [size,show empty.credit P = 0 from init.2,Nat.zero_add] at pay
    change (scanHandles lookup ids).time+(loadLines P empty records).time+z.state.credit P ≤ _
    omega

end DCH.Kinetic
