# T1 report: U-U defect T-segment pads
Files: defect_uu.py (run: `python3 defect_uu.py P0 eta eps [code|lightT]`), out_code.txt, out_lightT.txt, defect_rs0.py (sensitivity).

## Modelling choices (pads, in q-units, E-pad LB = 2 rho(a) rho(b) - dE, dE=min(d,2) as in defect.py)
- e_1 (coprime to u2*tau_1): pad1 = 2*y*rt - dE. y = rho lower bound of u2 (the U-U partner, same y as in the defect option).
- e_{t+1} (coprime to tau_t*u3): pad2 = 2*rt*r3 - dE. r3 = Q_U(kappa-0.01) (same as defect.py's rho2; u3 is a bridge other than u*,u2 so rho>=rho2).
- rt = Q_T(rho_T,hi) = rho of the lightest surviving T_A vertex. It lower-bounds BOTH tau_1 and tau_t (every surviving T vertex is >= it), so the worst case is covered whatever t is.
- Box score = max over y of min(old UU LBs, pad1, pad2) (pads only if T_A nonempty); T-U option unchanged (its pad is already in defect.py). Pads are only needed when t>=1.
- Hall integration: in marg(), for boxes where the U-U option is the preferred one, 2 extra demands with the pad LBs and weight 1/q (q=n0/6, n0=355617) are added whenever t=muh-j>0; max over j as before.

## Results (h=0.05, 609 defect boxes, 12,200 Hall boxes)
| setting | defect boxes failing with pads | worst min-LB | Hall baseline worst | Hall +2 pads worst | Hall failing |
|---|---|---|---|---|---|
| P0=31 eta=.10 eps=4.64e-6 | 41 of 609 (ALL have kappa_lo>=1.6) | -0.380 at (kappa,rho_T)=(1.95,0.0) | 0.0624 at (0.55,0,0.95) | 0.0624 (same box) | 0 |
| P0=43 eta=.08 eps=1.5e-6  | 31 of 609 (ALL have kappa_lo>=1.65) | -0.307 at (1.95,0.0) | 0.1362 at (0.55,0,0.95) | 0.1362 (same box) | 0 |
For kappa_lo<1 (the only boxes where t>=1 can be FORCED, since t=muh-j>=muh-kappa_lo): 209 boxes, worst min-LB 0.1429 (P0=31) / 0.1771 (P0=43) at (0.6,0.6), 0 failing, i.e. the pads do not lower the old minimum there.
Original defect.py reproduced: 0.1429 / 0.1771, 0 failing.

Interpretation of the 41/31 failures: they occur at large kappa with large dE (~kappa), where 2*rho*rho - dE < 0 for any pad; this is the same phenomenon as the template failure noted in the transcript (E can be entirely deleted). There t=0 (j=m+1 all bridges, no T-segment) is feasible since kappa_lo>=1>=mu, so the pads are not required; the Hall run (which takes max over j and charges pads only when t>0) confirms: 0 failing, margin unchanged. Literal reading of "confirm 0 failing boxes across the entire grid" for the defect-box score is therefore FALSE (41/31 failing) unless one adds the t=0 argument above. That argument is only model-level (Hall maximises over j); a hand proof that t=0 is allowed in U-U case is still needed (length 2(t+j)-1 with t=0: cycle u1 u2 u3 ... needs j=m+1 bridge links, check E/S-link LBs - covered by Hall at t=0).
Extra-demand absorption: an extra demand costs weight 1/q ~1.7e-5 q, versus slack 2/M=0.01; numerically the min margin is unchanged to 4 digits. The claim holds trivially (in q-units O(1) demands weigh 0); what matters is the pad LB value being >= its sorted position, which holds on all used boxes.

## Adversarial findings (holes in the model; NOT hidden)
1. **T-block window mismatch in marg() (certify_883_bulk.py).** Header says T-block = lightest t surviving T (after deleting lightest r), i.e. mass window [rho_T, rho_T+t]. Code uses cells(TV,TC,1-rh-t,1-rh), i.e. the t heaviest of the lowest 1-rho_T mass: heavier than the lightest-surviving T whenever t<=1-2 rho_T. With the literal lightest window (variant `lightT`) the bulk Hall check FAILS: P0=31: 5 boxes fail, worst -0.0598 at (kappa,rho_T,mu)=(0.95,0,0.95); P0=43: 3 fail, worst -0.0598 (same box). (The failing set is where heavy T-choice matters: kappa~0.8-0.95, rho_T=0, mu 0.9-0.95.) So the passing result is valid only for a strategy that picks "heavy" T, which must be justified (and must remain compatible with tau_def / the Shift Lemma and with the link pool 'rho rho'-r-t' that assumes unused T).
2. **Bridge window similarly** cells(UV,UC,kl-j,kl) = heaviest j of the lowest-k window, not lightest j.
3. **u* value in defect.py**: rs=Q_U(kappa_lo) is used as rho of the LIGHTEST vertex of U. For U = any k units (or k lowest) the lightest vertex can have rho=0.5 (Q_U(0)); with rs=Q_U(0), r2=Q_U(0.01) defect.py FAILS badly (P0=31: 359 failing boxes, worst -9, see defect_rs0.py). So defect.py implicitly assumes the lightest ~kappa mass of units has already been removed/discarded (delta_D drop / Slack Lemma) -- convention is undocumented in defect.py and must be tied to the adaptive drop precisely (D = k-1-r discards vs window [kappa,.]). Highest-priority item for T4/lead.
4. **T-U vs U-U choice**: options are existence statements (counting); TU option needs tau_def (rho>=x, could be heavy) to be IN the T-block, but marg() T-block is a fixed window not containing it; a swap argument (changes one pair) is needed. UU option: u2 (rho>=y) must also be among the bridges; same swap issue. kappa<0.05 boxes skipped (hand argument). Defect.py's grid for X,y is 0.02-step discrete (fine, pessimistic by existence).
5. Pads ignore that e_1,e_{t+1} must also be distinct from the other E-demands and from E-connectors: handled by the 2 extra demands in Hall (done), and coprimality of tau_1 with anything is not needed.

## Verdict
Pads: positive on all boxes where t>=1 can be forced (kappa_lo<1), min 0.143q/0.177q; Hall with 2 extra demands: 0 failing, margin unchanged (0.0624 / 0.1362). Pads fail (41/31 boxes) only for kappa_lo>=1.6, where t=0 is available -- needs the explicit t=0 argument. The bigger risks are items 1 and 3 above, which affect the baseline model itself.
