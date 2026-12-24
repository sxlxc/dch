module

public import DCH.Kinetic.EpochOperations

/-! Observable handles in a fixed kinetic epoch. The directory may change the
owning block of an existing handle when several ranks carry simultaneously. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Tournament

/-- Read a live line through its address. Dead and unallocated addresses
both produce the empty result. -/
def Directory.lineAt {h} (d : Directory h) (i : Address) : Option Point :=
  (d.cells i).bind fun c => if c.live then some c.line else none

theorem Directory.lineAt_install {h} (d : Directory h) (rs : List (Route h)) (r : Route h)
    (a : Point) (i : Address) :
    (d.install rs r a).ret.lineAt i = if i = d.fresh then some a else d.lineAt i := by
  obtain ⟨_,atFresh,atOld,_,_⟩ := d.install_spec rs r a
  by_cases eq : i = d.fresh
  · subst i; simp [lineAt,atFresh]
  · simp only [lineAt,atOld i eq,ite_eq_right eq]
    split <;> cases d.cells i <;> rfl

theorem Directory.lineAt_kill {h} (d : Directory h) (i k : Address) :
    (d.kill i).lineAt k = if k = i then none else d.lineAt k := by
  by_cases eq : k=i
  · subst k; cases get : d.cells i <;> simp [kill,lineAt,get]
  · simp [kill,lineAt,eq]

theorem EpochState.handles_insert {K H D j t} {A : Instance H D} (P : Primary K)
    {s v : EpochState K H A j t} {a : Point} {i} (run : (s.insert P a).ret = some (v,i)) :
    i = s.directory.fresh ∧ v.directory.fresh = i+1 ∧
      ∀ k, v.directory.lineAt k = if k = i then some a else s.directory.lineAt k := by
  cases ins : (s.layer.insert P (degree j) a).ret with
  | none => simp [EpochState.insert,insertLine,ins] at run
  | some l =>
    cases sel : (plan (degree j) s.layer.ranks).retired ++ s.layer.free with
    | nil => simp [EpochState.insert,insertLine,ins,sel] at run
    | cons r rest =>
      simp only [EpochState.insert,insertLine,ins,sel,Option.map_some,Option.some.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      exact ⟨rfl,(s.directory.install_spec _ _ _).1,s.directory.lineAt_install _ _ a⟩

theorem EpochState.handles_erase {K H D j t} {A : Instance H D} (P : Primary K)
    {s v : EpochState K H A j t} {i} (run : (s.erase P i).ret = some v) :
    v.directory.fresh = s.directory.fresh ∧
      ∀ k, v.directory.lineAt k = if k = i then none else s.directory.lineAt k := by
  unfold EpochState.erase deleteHandle at run
  split at run
  next c hc =>
    split at run
    · simp only [Option.map_some,Option.some.injEq] at run; subst v
      exact ⟨rfl,s.directory.lineAt_kill i⟩
    · simp at run
  next => simp at run

theorem Directory.live_of_read {h} {d : Directory h} {i p} (read : d.lineAt i = some p) :
    ∃ c, d.cells i = some c ∧ c.live = true ∧ c.line = p := by
  unfold lineAt at read
  cases get : d.cells i with
  | none => simp [get] at read
  | some c =>
    simp only [get,Option.bind_some] at read
    split at read
    next alive => exact ⟨c,rfl,alive,Option.some.inj read⟩
    next => contradiction

/-- The public live addresses represent exactly the mathematical set of
lines. This includes empty blocks and former answers retained lazily. -/
theorem EpochState.mem_live_iff {K H D j t} {A : Instance H D} (P : Primary K)
    (s : EpochState K H A j t) {n} (ok : s.OK P n) (p : Point) :
    p ∈ s.layer.live P ↔ ∃ i, s.directory.lineAt i = some p := by
  simp only [Layer.live,flatten_rank,mem_blockUnion,List.mem_map]
  constructor
  · rintro ⟨k,⟨r,hr,rfl⟩,hp⟩
    obtain ⟨i,c,cell,_,alive,line⟩ := (ok.2.2.points r p).1 hp
    exact ⟨i,by simp [Directory.lineAt,cell,alive,line]⟩
  · rintro ⟨i,read⟩
    obtain ⟨c,cell,alive,line⟩ := Directory.live_of_read read
    have mem := (ok.2.2.points c.slot p).2 ⟨i,c,cell,rfl,alive,line⟩
    refine ⟨_,⟨c.slot,?_,rfl⟩,mem⟩
    by_contra! absent
    rw [ok.1.unused _ absent,P.empty_set] at mem
    simp at mem

end DCH.Kinetic
