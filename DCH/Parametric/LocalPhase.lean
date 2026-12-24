module

public import DCH.Parametric.DirectoryAccess
public import DCH.Parametric.EpochReserve

/-! Stable public address lookup and the live-set iterator used to
rebuild an arbitrary-time heap at its historical doubling boundary. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ} {U : Set Point}

structure LocalPhase (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ)
    (U : Set Point) (j : ℕ) where
  data : Dynamic.Local hs hp point tag j
  index : LineMap.Table
  size : index.size≤data.outer.epoch.count
  numbered : data.outer.epoch.head.directory.fresh=data.outer.epoch.count
  names : ∀ i p,data.outer.read i=some p → index.find? (toLex p)=some i
  history : ∃ ps d cs t prim, Dynamic.CostTrace data ps d cs t prim ∧ (↑ps.toFinset : Set Point)⊆U

namespace LocalPhase

abbrev count (s : LocalPhase hs hp point tag U j) := s.data.outer.epoch.count
abbrev live (s : LocalPhase hs hp point tag U j) := s.data.outer.epoch.lines
abbrev balance (s : LocalPhase hs hp point tag U j) := Dynamic.reserve U s.data

def empty (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ)
    (U : Set Point) (j : ℕ) : LocalPhase hs hp point tag U j :=
  ⟨Dynamic.empty hs (Dynamic.OptimalPrimary hs) hp point tag j 0,∅,le_rfl,rfl,
    by intro i p read;change none=some p at read;contradiction,⟨[],0,[],0,0,.start _,by simp⟩⟩

theorem reached (s : LocalPhase hs hp point tag U j) : ∃ d k, Dynamic.Reach s.data s.count d k := by
  obtain ⟨ps,d,cs,t,prim,tr,_⟩ := s.history
  have reach := tr.volume.1.entries.1
  exact ⟨d,_,reach.counts.1 ▸ reach⟩

theorem inside (s : LocalPhase hs hp point tag U j) : (↑s.live : Set Point)⊆U := by
  obtain ⟨ps,d,cs,t,prim,tr,good⟩ := s.history
  exact fun _ m => good (tr.live m)

theorem funded (s : LocalPhase hs hp point tag U j) (gen : PairSeparated U) (big : 256≤j) (mon : Monotone E) :
    Dynamic.Funded U s.data := by
  obtain ⟨ps,d,cs,t,prim,tr,good⟩ := s.history
  obtain ⟨z,allow,_⟩ := Dynamic.priced_path tr good gen big mon
  exact ⟨z,allow⟩

theorem outsider {s : LocalPhase hs hp point tag U j} {i p} (read : s.data.outer.read i=some p) : i<s.count := by
  obtain ⟨c,m,_,_⟩ := Directory.live_of_read read
  change i<s.data.outer.epoch.count;rw [←s.numbered];exact s.data.outer.epoch.valid.2.2.allocated i c m

def scan (read : ℕ→Option Point) : ℕ→TimeM ℕ (List Point)
  | 0 => ⟨[],1⟩
  | n+1 =>
    let rest := scan read n
    match read n with
    | none => ⟨rest.ret,rest.time+3⟩
    | some p => ⟨p::rest.ret,rest.time+4⟩

theorem scan_ok (read : ℕ→Option Point) (n : ℕ) :
    (scan read n).ret=(List.range n).reverse.filterMap read ∧ (scan read n).time≤4*n+1 := by
  induction n with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    rw [List.range_succ,List.reverse_append]
    cases e : read n <;> simp [scan,e,ih.1] <;> omega

def survivors (s : LocalPhase hs hp point tag U j) : TimeM ℕ (List Point) := scan s.data.outer.read s.count

theorem surviving (s : LocalPhase hs hp point tag U j) :
    s.survivors.ret.Nodup ∧ s.survivors.ret.toFinset=s.live ∧ s.survivors.ret.length≤s.count := by
  have unique i k p (a : s.data.outer.read i=some p) (b : s.data.outer.read k=some p) :
      i=k := Option.some.inj ((s.names i p a).symm.trans (s.names k p b))
  have nd (xs : List ℕ) (ok : xs.Nodup) : (xs.filterMap s.data.outer.read).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons i xs ih =>
      obtain ⟨off,tail⟩ := List.nodup_cons.mp ok
      cases eq : s.data.outer.read i with
      | none => simpa [eq] using ih tail
      | some p =>
        simp only [List.filterMap_cons,eq]
        apply List.nodup_cons.mpr; refine ⟨?_,ih tail⟩
        rintro hit;obtain ⟨k,m,read⟩ := List.mem_filterMap.mp hit
        exact off (unique i k p eq read ▸ m)
  change (scan s.data.outer.read s.count).ret.Nodup ∧ _ ∧ _
  unfold survivors;rw [(scan_ok _ _).1]
  refine ⟨nd _ (List.nodup_reverse.mpr List.nodup_range),?_,(List.length_filterMap_le ..).trans_eq (List.length_reverse.trans List.length_range)⟩
  ext p;rw [s.data.outer.visible];simp only [List.mem_toFinset,List.mem_filterMap,List.mem_reverse,List.mem_range]
  exact ⟨fun ⟨i,_,m⟩ => ⟨i,m⟩,fun ⟨i,m⟩ => ⟨i,outsider m,m⟩⟩

def find (s : LocalPhase hs hp point tag U j) (p : Point) : TimeM ℕ Bool :=
  let z := LineMap.lookup s.index p
  ⟨decide (z.ret.bind s.data.outer.read=some p),z.time+3⟩

theorem find_ok (s : LocalPhase hs hp point tag U j) (p : Point) :
    ((s.find p).ret=true ↔ p∈s.live) ∧ (s.find p).time≤2*logBudget s.count+4 := by
  obtain ⟨look,work⟩ := LineMap.lookup_ok s.index p
  have bound : 2*logBudget s.index.size≤2*logBudget s.count := Nat.mul_le_mul_left 2 (Rebuild.logBudget_mono s.size)
  refine ⟨?_,by change (LineMap.lookup s.index p).time+3≤_;omega⟩
  rw [s.data.outer.visible]
  simp only [find,decide_eq_true_eq,look,Option.bind_eq_some_iff]
  exact ⟨fun ⟨i,_,m⟩ => ⟨i,m⟩,fun ⟨i,m⟩ => ⟨i,s.names _ _ m,m⟩⟩

def install (s : LocalPhase hs hp point tag U j) (p : Point)
    (big : 256≤j) (room : s.count+1≤2^(j+1)) (fresh : p∉s.live) (ticket : point (tag p)=p) (permit : p∈U) :
    TimeM ℕ (LocalPhase hs hp point tag U j) :=
  let z := s.data.outer.add p big room fresh
  let core := s.data.insert p big room fresh ticket
  let map := LineMap.write s.index p z.data.primary.address
  let observed := s.data.outer.add_read p big room fresh
  ⟨⟨core.ret,map.ret,(LineMap.write_size ..).trans ((Nat.succ_le_succ s.size).trans_eq z.count.symm), by
      change z.after.epoch.head.directory.fresh=z.after.epoch.count
      rw [observed.2.1,observed.1,s.numbered,z.count],
    by
      intro i q read;change z.after.read i=some q at read
      rw [observed.2.2] at read
      rw [LineMap.read_write]
      split at read
      next e => obtain rfl := Option.some.inj read;rw [ite_eq_left rfl];exact congrArg some e.symm
      next _ =>
        have ne : q≠p := fun e => fresh ((s.data.outer.visible p).mpr ⟨i,e ▸ read⟩)
        rw [ite_eq_right ne];exact s.names _ _ read,
    by
      obtain ⟨ps,d,cs,t,prim,run,good⟩ := s.history
      refine ⟨_,_,_,_,_,.add run p big room fresh ticket,?_⟩
      intro x m;rcases List.mem_append.mp (List.mem_toFinset.mp m) with prior|new_
      · exact good (List.mem_toFinset.mpr prior)
      · exact List.mem_singleton.mp new_ ▸ permit⟩,core.time+map.time+1⟩

theorem install_ok (s : LocalPhase hs hp point tag U j) (gen : PairSeparated U) (mon : Monotone E)
    (p : Point) (big room fresh ticket permit) :
    let z := s.install p big room fresh ticket permit
    z.ret.count=s.count+1 ∧ z.ret.live=Insert.insert p s.live ∧
    z.time+z.ret.balance≤s.balance+Dynamic.fixedFactor hs hp*j+2*logBudget s.count+3 := by
  let made := s.data.outer.add p big room fresh
  have amort := (Dynamic.reserve_insert gen mon s.data (s.funded gen big mon) p big room fresh ticket permit).2
  have tree := (LineMap.write_ok s.index p made.data.primary.address).2
  have bound : 2*logBudget s.index.size≤2*logBudget s.count := Nat.mul_le_mul_left 2 (Rebuild.logBudget_mono s.size)
  exact ⟨made.count,made.geometry,by
    change (s.data.insert p big room fresh ticket).time+(LineMap.write s.index p made.data.primary.address).time+1+Dynamic.reserve U (s.data.insert p big room fresh ticket).ret≤Dynamic.reserve U s.data+Dynamic.fixedFactor hs hp*j+2*logBudget s.count+3
    omega⟩

end LocalPhase
end DCH.Parametric.Outer.Catalog
