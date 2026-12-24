module

public import DCH.Merger.Machine.BridgeRayCachedProbe
public import DCH.Merger.Machine.BridgeRequestGate

/-! Filter the ray reported by a persistent finger against the actual
public guards. Each ray uses its own half-open convention, including
when an endpoint and a surviving public guard share a column. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open scoped Classical

def rayGuards (left : Bool) : Code := .seq (getX 36 30) (.seq (checkGuard left false 1) (checkGuard left true 3))
def requested (g left : Bool) (J : Inputs) (lo hi : Option Cell) :=
  (issued J g left).filter (activeTag (lo.map Cell.point) (hi.map Cell.point))

def selected (xs : List Cell) (tip : Option Cell) (left : Bool) (lo hi : Option Cell) :=
  tip.bind fun c => (found xs c).filter fun e => activeTag (lo.map Cell.point) (hi.map Cell.point) (tagged left e.1 e.2 c)

theorem guards_exec (left : Bool) (s : Mem) (a b c : Cell) (lo hi : Option Cell)
    (ray : s.reg 36=.ptr c.addr) (data : HasPayload s.heap c)
    (gl : s.reg 1=word lo) (gh : s.reg 3=word hi) (nil_ : s.reg 5=.nil)
    (lv : ∀ q∈lo,HasPayload s.heap q) (hv : ∀ q∈hi,HasPayload s.heap q) :
    ∃ t,(rayGuards left).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 18=(if activeTag (lo.map Cell.point) (hi.map Cell.point) (tagged left a b c) then s.reg 18 else .nil) ∧
      ∀ k,k≠18 → k≠30 → k≠31 → t.reg k=s.reg k := by
  let u := (s.put 30 (.ptr c.base)).put 30 (.scalar c.point.1)
  have col : (getX 36 30).exec s=some u := getX_exec data ray
  have ur (k : Reg) (h : k≠30) : u.reg k=s.reg k := by simp [u,Store.put,h]
  obtain ⟨v,checkL,lh,flagL,lr⟩ := checkGuard_column (s:=u) left false 1 lo c.point.1 gl rfl nil_ lv
  obtain ⟨t,checkR,rh,flagR,rr⟩ := checkGuard_column (s:=v) left true 3 hi c.point.1
    ((lr 3 (by decide) (by decide)).trans gh) ((lr 30 (by decide) (by decide)).trans rfl)
    ((lr 5 (by decide) (by decide)).trans nil_) (lh ▸ hv)
  refine ⟨t,by simp only [rayGuards,Script.exec,col,Option.bind_some,checkL,checkR],rh.trans lh,?_,
    fun k a b d => (rr k a d).trans ((lr k a d).trans (ur k b))⟩
  rw [flagR,flagL]
  have after (p : Cell) : (if left then p.point.1<c.point.1 else p.point.1≤c.point.1) ↔
      afterGuard (tagged left a b c) p.point := by cases left <;> simp [afterGuard,tagged,ordinate,le_iff_lt_or_eq]
  simp only [activeTag,Option.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,ite_true,after]
  split_ifs <;> first | rfl | tauto

def acceptedProbe (left : Bool) : Code := .seq (cachedProbe left) (.branch (.equal 18 5) .skip (rayGuards left))

theorem accepted_probe (s : Mem) (left : Bool) (xs : List Cell) (tip lo hi : Option Cell)
    (order : xs.Pairwise (fun a b => a.point.1<b.point.1)) (rows : ∀ a∈xs,HasPayload s.heap a)
    (data : ∀ c∈tip,HasPayload s.heap c) (cur : positioned s (atTip (oriented left xs) left tip))
    (pt : s.reg 36=word tip) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (gl : s.reg 1=word lo) (gh : s.reg 3=word hi) (lv : ∀ q∈lo,HasPayload s.heap q) (hv : ∀ q∈hi,HasPayload s.heap q) :
    ∃ t,(acceptedProbe left).exec s=some t ∧ t.heap=s.heap ∧ Ports t (selected xs tip left lo hi) ∧
      ∀ k,probeSafe k → t.reg k=s.reg k := by
  obtain ⟨u,probe_,heap,r,keep⟩ := cached_probe_exec s left xs tip order rows data cur pt nil_ zero
  have nilU := (keep 5 (by unfold probeSafe compareSafe triSafe;decide)).trans nil_
  cases value : tip.bind (found xs) with
  | none =>
    have stop : (Comparison.equal 18 5).target u=some true := by simp [Comparison.target,r.1,value,word,nilU]
    have none_ : selected xs tip left lo hi=none := by cases tip <;> simp_all [selected]
    exact ⟨u,by simp [acceptedProbe,Script.exec,probe_,stop],heap,none_ ▸ value ▸ r,keep⟩
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨c,src,hit⟩ := Option.bind_eq_some_iff.mp value
    have go : (Comparison.equal 18 5).target u=some false := by simp [Comparison.target,r.1,value,word,nilU]
    have cu : u.reg 36=.ptr c.addr := by simpa [src,word] using (keep 36 (by unfold probeSafe compareSafe triSafe;decide)).trans pt
    obtain ⟨t,gate,mem,flag,regs⟩ := guards_exec left u a b c lo hi cu (heap ▸ data c src)
      ((keep 1 (by unfold probeSafe compareSafe triSafe;decide)).trans gl) ((keep 3 (by unfold probeSafe compareSafe triSafe;decide)).trans gh)
      nilU (heap ▸ lv) (heap ▸ hv)
    refine ⟨t,by simp only [acceptedProbe,Script.exec,probe_,Option.bind_some,go,Bool.false_eq_true,ite_false,gate],mem.trans heap,?_,?_⟩
    · obtain ⟨pa,pb⟩ := r.2 _ _ value
      have old : u.reg 18=.ptr a.addr := by simpa [value,word] using r.1
      by_cases active : activeTag (lo.map Cell.point) (hi.map Cell.point) (tagged left a b c)
      · simp only [selected,src,Option.bind_some,hit,Option.filter_some,decide_eq_true active,ite_true,Ports,word,Option.map_some,Option.getD_some,Option.some.injEq,Prod.mk.injEq]
        exact ⟨by simpa [active,old] using flag,fun p q ids => ids.1 ▸ ids.2 ▸
          ⟨(regs 22 (by decide) (by decide) (by decide)).trans pa,(regs 23 (by decide) (by decide) (by decide)).trans pb⟩⟩
      · simpa [selected,src,hit,Option.filter_some,active,Ports,word] using flag
    · intro k h
      exact (regs k (fun eq => h.1.1.2 (by simp [eq])) (fun eq => h.1.1.2 (by simp [eq])) h.1.2.1).trans (keep k h)

theorem selected_iff (J : Inputs) (g left : Bool) (gp : GeneralPosition J.points) (ex : exclusive J)
    (xs : Bool→List Cell) (pts : ∀ d,(xs d).map Cell.point=UpperChain (J.side d).toFinset)
    (lo hi : Option Cell) (z : Tagged) :
    requested g left J lo hi=some z ↔ ∃ tip a b,tipOf (xs (!g)) left=some tip ∧
      found (xs g) tip=some (a,b) ∧ tagged left a b tip=z ∧ activeTag (lo.map Cell.point) (hi.map Cell.point) z := by
  rw [requested,Option.filter_eq_some_iff,identifies J g left gp ex xs pts]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t,a,b,src,hit,eq⟩,active⟩;exact ⟨t,a,b,src,hit,eq,active⟩
  · rintro ⟨t,a,b,src,hit,eq,active⟩;exact ⟨⟨t,a,b,src,hit,eq⟩,active⟩

end DCH.Merger.Physical.BridgeCode.RayScan
