module

public import DCH.Kinetic.OwnedInsert

/-! Integrate stable handle allocation and promotion with the actual
fixed-epoch insertion. Deletion receives the address returned here. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild Cslib.Algorithms.Lean

def insertLine {K H D h t} (P : Primary K) {A : Instance H D} (s : Layer K A t h) (d : Directory h)
    (g : ℕ) (a : Point) : TimeM ℕ (Option (Layer K A t h × Directory h × Address)) :=
  let run := s.insert P g a
  let p := plan g s.ranks
  match run.ret,p.retired++s.free with
  | some v,r::_ =>
    let tab := d.install p.retired r a
    ⟨some (v,tab.ret,d.fresh),run.time+tab.time+p.retired.length+1+
      (p.first.length+1)+2*(p.retired.length+p.levels+1)⟩
  | _,_ => ⟨none,run.time+1⟩

theorem mem_blockUnion_map {ι K} [DecidableEq ι] (P : Primary K) (get : ι → K) (xs : List ι) :
    blockUnion P (xs.map get) = xs.toFinset.biUnion (fun i => P.lines (get i)) := by
  ext p; simp [mem_blockUnion]

theorem insert_directory {K H D h t} (P : Primary K) {A : Instance H D} (s : Layer K A t h) (d : Directory h)
    (ok : s.OK P) (dir : d.OK (fun r => P.lines (s.blocks.get r)) (fun r => P.weight (s.blocks.get r)))
    (a : Point) (fresh : a ∉ s.live P) (g B : ℕ) (cap : s.ranks.flatten.length ≤ B)
    (room : ∀ i, ((plan g s.ranks).finish i).flatten.length ≤ B)
    (allocated : B ≤ s.ranks.flatten.length + s.free.length) :
    let run := insertLine P s d g a
    ∃ v tab addr, run.ret = some (v,tab,addr) ∧ v.OK P ∧ v.live P = insert a (s.live P) ∧
      tab.OK (fun r => P.lines (v.blocks.get r)) (fun r => P.weight (v.blocks.get r)) ∧
      ∃ c, tab.cells addr = some c ∧ c.line = a ∧ c.live = true := by
  let bs := rankData s.blocks.get s.ranks
  let x := (P.singleton a).ret
  let p := plan g s.ranks
  let z := carry P g x bs
  let seed := (winner s.secondary.events).ret
  obtain ⟨r,next,pick⟩ := List.exists_cons_of_ne_nil (plan_available g s.ranks s.free seed ((room seed).trans allocated))
  let tab := (d.install p.retired r a).ret
  have phy := readCarry_spec P g s.blocks x s.ranks
  have hx : P.lines x = {a} := P.leaf_set a
  have sep : Apart P (x::bs.flatten) := by
    refine List.pairwise_cons.mpr ⟨?_,ok.apart⟩
    intro k hk; rw [hx,Finset.disjoint_singleton_left]
    exact fun hm => fresh ((mem_blockUnion ..).2 ⟨k,hk,hm⟩)
  obtain ⟨v,run,hv,live⟩ := insert_valid P s ok a fresh g B cap room allocated
  have fields : v.blocks = (Layer.putBlock P s.blocks p.retired r z.entry).ret := by
    simp only [Layer.insert,show (P.singleton a).ret = x from rfl,phy.1,phy.2.1,pick] at run
    injection run with eq; exact congrArg Layer.blocks eq.symm
  have align : p.retired.map s.blocks.get = z.retired := plan_retired P g s.blocks.get x s.ranks
  have groupSets := (carry_entry P g x bs sep).1
  change P.lines z.entry = P.lines x ∪ blockUnion P z.retired at groupSets
  rw [hx,←align,mem_blockUnion_map,Finset.singleton_union] at groupSets
  have groupW := (carry_entry P g x bs sep).2
  change P.weight z.entry = P.weight x + massOf P.weight z.retired at groupW
  rw [←align,show P.weight x = 1 from P.leaf_weight a] at groupW
  let oldW (i) := P.weight (s.blocks.get i)
  have slots (i : Route h) : v.blocks.get i = if i=r then z.entry else if i ∈ p.retired then P.empty else s.blocks.get i := by
    rw [fields]; apply (Layer.putBlock_spec ..).1
  have L (i : Route h) : P.lines (v.blocks.get i) = publishedLines (fun j => P.lines (s.blocks.get j)) p.retired r a i := by
    rw [slots]; unfold publishedLines; split
    · exact groupSets
    · split
      · exact P.empty_set
      · rfl
  have W (i : Route h) : P.weight (v.blocks.get i) = publishedWeight oldW p.retired r i := by
    rw [slots]; unfold publishedWeight; split
    · simpa [massOf,oldW,Function.comp_def] using groupW
    · split
      · exact P.empty_weight
      · rfl
  have vacancy : r ∈ p.retired ∨ d.handles.get r = [] := by
    have mem : r ∈ p.retired++s.free := pick ▸ List.mem_cons_self
    rcases List.mem_append.mp mem with used|free
    · exact Or.inl used
    · have blank := ok.unused r (fun hr => (List.nodup_append.mp ok.distinct).2.2 r hr r free rfl)
      have bound := dir.sizes r
      rw [blank,P.empty_weight] at bound
      exact Or.inr (List.length_eq_zero_iff.mp bound)
  have fa (i c) (hc : d.cells i = some c) (az : c.live = true) : c.line ≠ a := by
    intro eq
    have stored := (dir.points c.slot c.line).2 ⟨i,c,hc,rfl,az,rfl⟩
    have used : c.slot ∈ s.ranks.flatten := by
      by_contra! hh; rw [ok.unused c.slot hh,P.empty_set] at stored; simp at stored
    apply fresh; change a ∈ blockUnion P bs.flatten
    apply (mem_blockUnion ..).2
    exact ⟨s.blocks.get c.slot,by rw [flatten_rank]; exact List.mem_map_of_mem used,eq ▸ stored⟩
  have directory := d.retarget_ok _ _ dir p.retired r a vacancy fa
  refine ⟨v,tab,d.fresh,by simp [insertLine,run,pick,p,tab],hv,live,?_,?_⟩
  · rw [funext L,funext W]; exact directory
  · exact ⟨⟨a,r,true⟩,(d.install_spec p.retired r a).2.1,rfl,rfl⟩

end DCH.Kinetic
